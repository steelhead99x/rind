// RindBench by kixel.ai, v15 (all libraries): one screen, no scrolling. A data-driven
// picker of every library x operation this build of rind-devbench can time,
// and a live summary of the run.
// The catalog (rows, libraries, sections) comes from the Rust core; nothing
// here names an operation or a library.
#import <UIKit/UIKit.h>
#include <netdb.h>
#include <sys/socket.h>
#include <fcntl.h>
#include <unistd.h>
#include <poll.h>
#include <errno.h>
#include <float.h>
#include <stdio.h>

extern char *devbench_catalog_json(void);
extern int devbench_start_with_collector(const char *config, int fd);
extern char *devbench_status_json(void);
extern void devbench_stop(void);
extern void devbench_free(char *p);
extern void devbench_set_keys_dir(const char *path);
extern void devbench_apply_denies(void);

static id JSON(char *p) {
  if (!p) return nil;
  NSData *d = [NSData dataWithBytes:p length:strlen(p)];
  devbench_free(p);
  return [NSJSONSerialization JSONObjectWithData:d options:0 error:nil];
}
static NSString *Fmt(double ns) {
  if (ns >= 1e6) return [NSString stringWithFormat:@"%.2f ms", ns / 1e6];
  if (ns >= 1e3) return [NSString stringWithFormat:@"%.2f µs", ns / 1e3];
  return [NSString stringWithFormat:@"%.0f ns", ns];
}
static NSTimeInterval Uptime(void) {
  return NSProcessInfo.processInfo.systemUptime;
}

@interface CollectorProbe : NSObject
@property (atomic) BOOL canceled;
@end
@implementation CollectorProbe
@end

static BOOL WaitForCollectorNetwork(NSTimeInterval deadline, CollectorProbe *probe) {
  NSTimeInterval remaining = deadline - Uptime();
  if (probe.canceled || remaining <= 0) return NO;
  usleep((useconds_t)(1e6 * MIN(0.2, remaining)));
  return !probe.canceled && Uptime() < deadline;
}

// This runs on the bounded collector worker. The UI also enforces the same
// deadline independently, since getaddrinfo itself can outlive a deadline.
static int ConnectCollector(NSString *host, NSNumber *port, NSTimeInterval deadline, CollectorProbe *probe) {
  struct addrinfo hints = {0}, *res = NULL;
  hints.ai_socktype = SOCK_STREAM;
  hints.ai_flags = AI_NUMERICSERV | AI_NUMERICHOST;
  if ([host hasPrefix:@"["] && [host hasSuffix:@"]"])
    host = [host substringWithRange:NSMakeRange(1, host.length - 2)];
  NSString *portText = port.stringValue;
  if (probe.canceled || Uptime() >= deadline) return -1;
  int error = getaddrinfo(host.UTF8String, portText.UTF8String, &hints, &res);
  if (error && ![host containsString:@":"] && !probe.canceled && Uptime() < deadline) {
    hints.ai_flags = AI_NUMERICSERV;
    NSString *name = host.lowercaseString;
    BOOL local = [name hasSuffix:@".local"] || [name hasSuffix:@".local."];
    do {
      error = getaddrinfo(host.UTF8String, portText.UTF8String, &hints, &res);
      // Local Network permission also applies to multicast DNS for .local.
      // The resolver may report a temporary failure or no records during the alert.
    } while (local && (error == EAI_AGAIN || error == EAI_NONAME || error == EAI_NODATA || error == EAI_FAIL
                       || (error == EAI_SYSTEM && (errno == EACCES || errno == EPERM)))
             && WaitForCollectorNetwork(deadline, probe));
  }
  if (error) return -1;
  int connected = -1;
  do {
    BOOL waitingForNetwork = NO;
    for (struct addrinfo *a = res; a && !probe.canceled && Uptime() < deadline; a = a->ai_next) {
      int fd = socket(a->ai_family, a->ai_socktype, a->ai_protocol);
      if (fd < 0) continue;
      int one = 1;
      int failure = 0;
      BOOL ok = NO;
      if (setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof one) == 0 &&
          fcntl(fd, F_SETFL, O_NONBLOCK) == 0) {
        if (connect(fd, a->ai_addr, a->ai_addrlen) == 0) ok = YES;
        else if ((failure = errno) == EINPROGRESS) {
          NSTimeInterval attempt = MIN(deadline, Uptime() + 2);
          struct pollfd p = {fd, POLLOUT, 0};
          while (!probe.canceled && Uptime() < attempt) {
            int ms = (int)(1000 * MAX(0, MIN(0.05, attempt - Uptime())));
            if (ms == 0) break;
            int polled = poll(&p, 1, ms);
            if (polled == 0 || (polled < 0 && errno == EINTR)) continue;
            socklen_t len = sizeof failure;
            ok = polled == 1 && getsockopt(fd, SOL_SOCKET, SO_ERROR, &failure, &len) == 0 && failure == 0;
            break;
          }
        }
      }
      if (ok && !probe.canceled && Uptime() < deadline) { connected = fd; break; }
      close(fd);
      // TN3179: BSD connects can fail while the Local Network alert is up.
      // A refusal by a reachable peer, including an unused local port, is final.
      waitingForNetwork |= failure == EACCES || failure == EPERM ||
                           failure == ENETUNREACH || failure == EHOSTUNREACH || failure == ENETDOWN;
    }
    if (connected >= 0 || !waitingForNetwork) break;
  } while (WaitForCollectorNetwork(deadline, probe));
  if (res) freeaddrinfo(res);
  return connected;
}
// Launch arguments, the iOS twin of Android's adb extras, for a device runner:
//   xcrun devicectl device process launch --device UDID ai.kixel.rindbench \
//     -preset quick -libraries rind,ring -sections AEADs -autostart YES [-host H -port P]
// Read from the argument domain only, so nothing carries over to a later launch.
static NSString *Arg(NSString *k) {
  id v = [NSUserDefaults.standardUserDefaults volatileDomainForName:NSArgumentDomain][k];
  if ([v isKindOfClass:NSString.class]) return v;
  return [v respondsToSelector:@selector(stringValue)] ? [v stringValue] : nil;
}
static BOOL ArgOn(NSString *k) {
  NSString *v = Arg(k).lowercaseString;
  return [v isEqual:@"yes"] || [v isEqual:@"true"] || [v isEqual:@"1"];
}
// A comma-separated argument's names, in order and without repeats.
static NSArray<NSString *> *ArgNames(NSString *k) {
  NSMutableOrderedSet *out = [NSMutableOrderedSet new];
  for (NSString *p in [Arg(k) componentsSeparatedByString:@","]) {
    NSString *t = [p stringByTrimmingCharactersInSet:NSCharacterSet.whitespaceCharacterSet];
    if (t.length) [out addObject:t];
  }
  return out.array;
}
static NSSet<NSString *> *ArgList(NSString *k) { return [NSSet setWithArray:ArgNames(k)]; }
// Battle codes use the same ASCII alphabet as the public Battle service.
static NSString *BattleCode(NSString *raw) {
  NSString *code = [raw stringByTrimmingCharactersInSet:NSCharacterSet.whitespaceAndNewlineCharacterSet];
  if (!code.length) return @"";
  if (code.length != 6 || ![code canBeConvertedToEncoding:NSASCIIStringEncoding]) return nil;
  code = code.uppercaseString;
  NSCharacterSet *valid = [NSCharacterSet characterSetWithCharactersInString:@"ABCDEFGHJKMNPQRSTUVWXYZ23456789"];
  return [code rangeOfCharacterFromSet:valid.invertedSet].location == NSNotFound ? code : nil;
}

// One RINDBENCH_RUN line on stderr, which `devicectl ... --console` shows, for a runner watching an
// autostart without seeing the screen.
static void RunLine(NSDictionary *d) {
  NSData *js = [NSJSONSerialization dataWithJSONObject:d options:0 error:nil];
  if (!js) return;
  fprintf(stderr, "RINDBENCH_RUN %s\n", [[NSString alloc] initWithData:js encoding:NSUTF8StringEncoding].UTF8String);
  fflush(stderr);
}

// Match the light and dark Android instrument palettes (Theme.instrumentColors).
static UIColor *PaletteColor(unsigned int light, unsigned int dark) {
  return [UIColor colorWithDynamicProvider:^UIColor *(UITraitCollection *traits) {
    unsigned int rgb = traits.userInterfaceStyle == UIUserInterfaceStyleDark ? dark : light;
    return [UIColor colorWithRed:((rgb >> 16) & 255) / 255.0 green:((rgb >> 8) & 255) / 255.0
                            blue:(rgb & 255) / 255.0 alpha:1];
  }];
}
#define C_BG PaletteColor(0xF5F6F8, 0x07090D)
#define C_CARD PaletteColor(0xEBEEF2, 0x121820)
#define C_LINE PaletteColor(0x9FAFC1, 0x2A3340)
#define C_CHIP PaletteColor(0xE1E6ED, 0x1B2430)
#define C_MUTED PaletteColor(0x425064, 0xB5C0CE)
#define C_TEXT PaletteColor(0x161C24, 0xE7ECF2)
#define C_ACCENT PaletteColor(0x4F6A00, 0xADD500)
#define C_ON_ACCENT PaletteColor(0xFFFFFF, 0x192400)
#define C_AMBER PaletteColor(0x704400, 0xFFB020)
#define C_SELECTED PaletteColor(0xDFE9BE, 0x2B3613)
#define C_ON_SELECTED PaletteColor(0x334700, 0xDAEE9A)
#define C_GOOD C_ACCENT
#define C_BAD PaletteColor(0xBA1A1A, 0xFFB4AB)

static NSString *const kConsent = @"The run keeps the CPU busy (minutes on Quick, longer on Full) and warms the device. "
  "It sends only timings and the model, chip, OS version and CPU features to the computer that installed this app. "
  "No name, account, serial or location. Results are also saved on this device.";

// Lays its subviews out left to right, wrapping to a new line when one is full.
@interface Flow : UIView
@property CGFloat gap;
@end
@implementation Flow
- (CGSize)fit:(CGFloat)width place:(BOOL)place {
  CGFloat x = 0, y = 0, line = 0;
  for (UIView *v in self.subviews) {
    CGSize s = [v sizeThatFits:CGSizeMake(width, CGFLOAT_MAX)];
    s.width = MIN(s.width, width);
    if (x > 0 && x + s.width > width) { x = 0; y += line + self.gap; line = 0; }
    if (place) v.frame = CGRectMake(x, y, s.width, s.height);
    x += s.width + self.gap; line = MAX(line, s.height);
  }
  return CGSizeMake(width, self.subviews.count ? y + line : 0);
}
- (void)layoutSubviews {
  [super layoutSubviews];
  CGFloat h = [self fit:self.bounds.size.width place:YES].height;
  // Only when the wrapped height changed, so layout settles.
  if (h != self.bounds.size.height) [self invalidateIntrinsicContentSize];
}
- (CGSize)intrinsicContentSize {
  CGFloat w = self.bounds.size.width;
  return CGSizeMake(UIViewNoIntrinsicMetric, w > 0 ? [self fit:w place:NO].height : 30);
}
@end

@interface VC : UIViewController
@end

@implementation VC {
  UIStackView *body, *leftCol, *pickCard, *runCard, *resultsCard, *collectorCard;
  UILabel *picksLbl;
  UIScrollView *pickScroll;
  CGFloat flashedFor;
  BOOL isWide, isShort, showingRun;
  Flow *libFlow, *secFlow;
  UILabel *deviceLbl, *collectorLbl, *statusLbl, *currentLbl, *scoreLbl, *behindLbl;
  UIProgressView *progress;
  UISwitch *agree; UISegmentedControl *preset;
  UIButton *startBtn, *stopBtn, *clearBtn, *contenderBtn;
  BOOL running;
  BOOL launchBackgrounded;
  BOOL autostartQueued;  // -autostart's delayed start, until it fires or a start by hand takes its place
  NSUInteger collectorTicket;
  BOOL collectorPending, collectorWorkerBusy;
  NSTimeInterval autostartDeadline;
  NSString *startTitleBeforeProbe;
  CollectorProbe *collectorProbe;
  BOOL autostartRun;     // the current start is -autostart's: its outcome goes to stderr
  // The last run's picker selection, as sets of library and group names, and what that run sent: a run
  // started by hand with the picker untouched since sends the same, so rerunning an autostart doesn't widen
  // its names to what the picker shows (a "More" chip stands for every More group); a chip tap forgets them.
  NSArray<NSSet *> *lastPicker;
  NSArray<NSString *> *lastLibs, *lastSecs;
  BOOL pickedSinceQueued;  // a chip was tapped while the -autostart waited, so its names don't stand for the picker
  NSDictionary *catalog;
  NSMutableDictionary<NSString *, UIButton *> *libChips, *secChips;
  NSArray<NSString *> *moreSections;
  UIButton *moreChip;
  NSTimer *timer;
}

#pragma mark - building blocks

- (UILabel *)label:(NSString *)t size:(CGFloat)s weight:(UIFontWeight)w color:(UIColor *)c {
  UILabel *l = [UILabel new]; l.text = t; l.numberOfLines = 0; l.textColor = c ?: C_TEXT;
  l.font = [UIFont systemFontOfSize:s weight:w]; return l;
}
- (UILabel *)heading:(NSString *)t {
  UILabel *l = [self label:t.uppercaseString size:12 weight:UIFontWeightBold color:C_MUTED];
  l.attributedText = [[NSAttributedString alloc] initWithString:t.uppercaseString attributes:@{
    NSKernAttributeName: @1.2, NSFontAttributeName: l.font, NSForegroundColorAttributeName: C_MUTED}];
  return l;
}
- (UIStackView *)card:(NSArray<UIView *> *)views {
  UIStackView *s = [[UIStackView alloc] initWithArrangedSubviews:views];
  s.axis = UILayoutConstraintAxisVertical; s.spacing = 8; s.layoutMarginsRelativeArrangement = YES;
  s.layoutMargins = UIEdgeInsetsMake(12, 14, 12, 14); s.backgroundColor = C_CARD; s.layer.cornerRadius = 16;
  s.layer.borderWidth = 1; s.layer.borderColor = C_LINE.CGColor; s.clipsToBounds = YES; return s;
}
// Buttons are drawn from a UIButtonConfiguration (contentEdgeInsets and the
// titleLabel/tint setters are deprecated or ignored once one is set). The app
// paints every state itself, so automatic state updates are off.
static UIButtonConfiguration *ButtonConfig(NSString *title, UIFont *font, NSDirectionalEdgeInsets insets, CGFloat radius) {
  UIButtonConfiguration *c = [UIButtonConfiguration plainButtonConfiguration];
  c.title = title;
  c.contentInsets = insets;
  c.titleLineBreakMode = NSLineBreakByTruncatingTail;
  c.titleTextAttributesTransformer = ^NSDictionary<NSAttributedStringKey, id> *(NSDictionary<NSAttributedStringKey, id> *in) {
    NSMutableDictionary *out = [in mutableCopy]; out[NSFontAttributeName] = font; return out;
  };
  c.background.cornerRadius = radius;
  c.cornerStyle = UIButtonConfigurationCornerStyleFixed;
  return c;
}
- (UIButton *)chip:(NSString *)title on:(BOOL)on enabled:(BOOL)en {
  BOOL small = [self compact];
  // Explicit button states keep UIKit's system tint off the picker labels.
  UIButton *b = [UIButton buttonWithType:UIButtonTypeCustom];
  b.contentEdgeInsets = small ? UIEdgeInsetsMake(5, 10, 5, 10) : UIEdgeInsetsMake(7, 12, 7, 12);
  b.layer.cornerRadius = small ? 13 : 15;
  b.layer.borderWidth = 1;
  b.titleLabel.font = [UIFont systemFontOfSize:small ? 13 : 14 weight:UIFontWeightSemibold];
  b.titleLabel.lineBreakMode = NSLineBreakByTruncatingTail;
  [b setTitle:title forState:UIControlStateNormal];
  [b setTitleColor:C_TEXT forState:UIControlStateNormal];
  [b setTitleColor:C_ON_SELECTED forState:UIControlStateSelected];
  [b setTitleColor:C_ON_SELECTED forState:UIControlStateSelected | UIControlStateHighlighted];
  [b setTitleColor:C_MUTED forState:UIControlStateDisabled];
  [b setTitleColor:C_MUTED forState:UIControlStateDisabled | UIControlStateSelected];
  b.selected = on; b.enabled = en;
  [b addTarget:self action:@selector(chipTapped:) forControlEvents:UIControlEventTouchUpInside];
  [self paintChip:b]; return b;
}
- (void)paintChip:(UIButton *)b {
  b.backgroundColor = b.selected ? C_SELECTED : C_CHIP;
  b.layer.borderColor = (b.selected ? C_SELECTED : C_LINE).CGColor;
  b.alpha = b.enabled ? 1 : 0.45;
}
- (UIButton *)button:(NSString *)t action:(SEL)a primary:(BOOL)primary {
  UIButtonConfiguration *c = ButtonConfig(t, [UIFont systemFontOfSize:17 weight:UIFontWeightBold],
      NSDirectionalEdgeInsetsMake(11, 22, 11, 22), 12);
  c.background.backgroundColor = primary ? C_ACCENT : C_CHIP;
  c.baseForegroundColor = primary ? C_ON_ACCENT : C_TEXT;
  UIButton *b = [UIButton buttonWithConfiguration:c primaryAction:nil];
  b.automaticallyUpdatesConfiguration = NO;
  [b addTarget:self action:a forControlEvents:UIControlEventTouchUpInside]; return b;
}
// A configured button's title lives in its configuration.
static void SetTitle(UIButton *b, NSString *t) {
  BOOL updates = b.automaticallyUpdatesConfiguration;
  b.automaticallyUpdatesConfiguration = YES;
  UIButtonConfiguration *c = b.configuration; c.title = t; b.configuration = c;
  b.automaticallyUpdatesConfiguration = updates;
}

#pragma mark - layout

- (void)viewDidLoad {
  [super viewDidLoad];
  self.view.backgroundColor = C_BG;
  libChips = [NSMutableDictionary new]; secChips = [NSMutableDictionary new];

  // App bar and device summary.
  UILabel *title = [self label:@"RindBench" size:26 weight:UIFontWeightBold color:nil];
  title.accessibilityTraits |= UIAccessibilityTraitHeader;
  UILabel *tag = [self label:@"by kixel.ai" size:13 weight:UIFontWeightSemibold color:C_AMBER];
  UIImageView *mark = [[UIImageView alloc] initWithImage:[UIImage imageNamed:@"rind-mark"]];
  mark.contentMode = UIViewContentModeScaleAspectFit;
  mark.isAccessibilityElement = NO;
  [NSLayoutConstraint activateConstraints:@[
    [mark.widthAnchor constraintEqualToConstant:30],
    [mark.heightAnchor constraintEqualToConstant:30],
  ]];
  UIStackView *name = [[UIStackView alloc] initWithArrangedSubviews:@[title, tag]];
  name.axis = UILayoutConstraintAxisVertical;
  name.spacing = 1; name.alignment = UIStackViewAlignmentLeading;
  contenderBtn = [self button:@"Contender" action:@selector(showContender) primary:NO];
  contenderBtn.accessibilityHint = @"Find a battle and open it in your browser";
  contenderBtn.enabled = NO;
  [contenderBtn setContentHuggingPriority:UILayoutPriorityRequired forAxis:UILayoutConstraintAxisHorizontal];
  UIButton *details = [UIButton buttonWithType:UIButtonTypeInfoLight];
  details.tintColor = C_MUTED;
  details.accessibilityLabel = @"Details";
  [details addTarget:self action:@selector(showDetails) forControlEvents:UIControlEventTouchUpInside];
  [details.widthAnchor constraintGreaterThanOrEqualToConstant:44].active = YES;
  [details.heightAnchor constraintGreaterThanOrEqualToConstant:44].active = YES;
  UIStackView *titleRow = [[UIStackView alloc] initWithArrangedSubviews:@[mark, name, [UIView new], contenderBtn, details]];
  titleRow.spacing = 6; titleRow.alignment = UIStackViewAlignmentCenter;
  deviceLbl = [self label:@"Reading the list of tests…" size:13 weight:UIFontWeightMedium color:C_MUTED];
  deviceLbl.numberOfLines = 2;
  collectorLbl = [self label:@"Checking results delivery…" size:13 weight:UIFontWeightRegular color:C_MUTED];
  collectorLbl.numberOfLines = 2;
  UIStackView *header = [[UIStackView alloc] initWithArrangedSubviews:@[titleRow, deviceLbl]];
  header.axis = UILayoutConstraintAxisVertical; header.spacing = 4;

  // Left column: what to run, and how.
  libFlow = [Flow new]; libFlow.gap = 8;
  secFlow = [Flow new]; secFlow.gap = 8;
  // The chips sit in their own scroller: on a short screen the picker gives
  // up height, and the chips that do not fit stay reachable by scrolling the
  // picker, while the rest of the screen stays put.
  UIStackView *chips = [[UIStackView alloc] initWithArrangedSubviews:@[[self heading:@"Libraries"], libFlow, [self heading:@"Operations"], secFlow]];
  chips.axis = UILayoutConstraintAxisVertical; chips.spacing = 10; [chips setCustomSpacing:16 afterView:libFlow];
  chips.translatesAutoresizingMaskIntoConstraints = NO;
  pickScroll = [UIScrollView new]; pickScroll.alwaysBounceVertical = NO; pickScroll.showsHorizontalScrollIndicator = NO;
  pickScroll.indicatorStyle = UIScrollViewIndicatorStyleDefault;
  [pickScroll addSubview:chips];
  [NSLayoutConstraint activateConstraints:@[
    [chips.topAnchor constraintEqualToAnchor:pickScroll.contentLayoutGuide.topAnchor],
    [chips.bottomAnchor constraintEqualToAnchor:pickScroll.contentLayoutGuide.bottomAnchor],
    [chips.leadingAnchor constraintEqualToAnchor:pickScroll.contentLayoutGuide.leadingAnchor],
    [chips.trailingAnchor constraintEqualToAnchor:pickScroll.contentLayoutGuide.trailingAnchor],
    [chips.widthAnchor constraintEqualToAnchor:pickScroll.frameLayoutGuide.widthAnchor],
  ]];
  // The scroller wants the chips' whole height, and gives it up before the run controls do.
  NSLayoutConstraint *natural = [pickScroll.heightAnchor constraintEqualToAnchor:chips.heightAnchor];
  natural.priority = UILayoutPriorityDefaultHigh - 10; natural.active = YES;
  NSLayoutConstraint *reachable = [pickScroll.heightAnchor constraintGreaterThanOrEqualToConstant:56];
  reachable.priority = UILayoutPriorityRequired - 1; reachable.active = YES;
  UIStackView *pick = [self card:@[pickScroll]];
  pickCard = pick;

  preset = [[UISegmentedControl alloc] initWithItems:@[@"Quick", @"Full"]];
  preset.accessibilityLabel = @"Benchmark duration";
  preset.selectedSegmentIndex = 0; preset.selectedSegmentTintColor = C_ACCENT;
  [preset setTitleTextAttributes:@{NSForegroundColorAttributeName: C_ON_ACCENT} forState:UIControlStateSelected];
  [preset setTitleTextAttributes:@{NSForegroundColorAttributeName: C_TEXT} forState:UIControlStateNormal];
  agree = [UISwitch new]; agree.onTintColor = C_ACCENT;
  [agree addTarget:self action:@selector(agreeChanged) forControlEvents:UIControlEventValueChanged];
  agree.accessibilityLabel = @"Share timings and device info";
  UILabel *agreeL = [self label:@"Share timings and device info" size:14 weight:UIFontWeightRegular color:nil];
  UIButton *info = [UIButton buttonWithType:UIButtonTypeInfoLight]; info.tintColor = C_ACCENT;
  info.accessibilityLabel = @"Benchmark duration and data sharing";
  [info addTarget:self action:@selector(showConsent) forControlEvents:UIControlEventTouchUpInside];
  [agreeL setContentHuggingPriority:UILayoutPriorityDefaultLow forAxis:UILayoutConstraintAxisHorizontal];
  [info.widthAnchor constraintGreaterThanOrEqualToConstant:44].active = YES;
  [info.heightAnchor constraintGreaterThanOrEqualToConstant:44].active = YES;
  UIStackView *agreeRow = [[UIStackView alloc] initWithArrangedSubviews:@[agreeL, info, agree]];
  agreeRow.spacing = 10; agreeRow.alignment = UIStackViewAlignmentCenter;
  startBtn = [self button:@"Start" action:@selector(startTapped) primary:YES]; startBtn.enabled = NO; startBtn.alpha = 0.4;
  stopBtn = [self button:@"Stop" action:@selector(stopTapped) primary:NO]; stopBtn.hidden = YES;
  clearBtn = [self button:@"Clear" action:@selector(clearTapped) primary:NO]; clearBtn.hidden = YES;
  UIStackView *btns = [[UIStackView alloc] initWithArrangedSubviews:@[startBtn, stopBtn, clearBtn]];
  btns.spacing = 10; btns.distribution = UIStackViewDistributionFillEqually;
  UIStackView *run = [self card:@[agreeRow, btns]];
  runCard = run;
  if ([Arg(@"preset") isEqual:@"full"]) preset.selectedSegmentIndex = 1;

  UIView *leftSpring = [UIView new];
  [leftSpring setContentHuggingPriority:UILayoutPriorityDefaultLow - 1 forAxis:UILayoutConstraintAxisVertical];
  UIImageView *cloud = [[UIImageView alloc] initWithImage:[UIImage systemImageNamed:@"icloud"]];
  cloud.tintColor = C_ACCENT;
  cloud.contentMode = UIViewContentModeScaleAspectFit;
  cloud.isAccessibilityElement = NO;
  [cloud.widthAnchor constraintEqualToConstant:24].active = YES;
  UILabel *collectorHeading = [self label:@"Results delivery" size:14 weight:UIFontWeightSemibold color:nil];
  UIStackView *collectorText = [[UIStackView alloc] initWithArrangedSubviews:@[collectorHeading, collectorLbl]];
  collectorText.axis = UILayoutConstraintAxisVertical;
  collectorText.spacing = 3;
  UIStackView *collectorRow = [[UIStackView alloc] initWithArrangedSubviews:@[cloud, collectorText]];
  collectorRow.alignment = UIStackViewAlignmentCenter;
  collectorRow.spacing = 10;
  collectorCard = [self card:@[collectorRow]];
  leftCol = [[UIStackView alloc] initWithArrangedSubviews:@[preset, pick, collectorCard, leftSpring]];
  leftCol.axis = UILayoutConstraintAxisVertical; leftCol.spacing = 12;

  // Right column: the run, summarised to fit. Every row's full timings go to
  // the collector and to this device's files.
  statusLbl = [self label:@"" size:16 weight:UIFontWeightBold color:C_ACCENT];
  // On a narrow screen the picker folds away during and after a run, and this line stands in for it.
  picksLbl = [self label:@"" size:13 weight:UIFontWeightMedium color:C_ACCENT]; picksLbl.hidden = YES;
  progress = [[UIProgressView alloc] initWithProgressViewStyle:UIProgressViewStyleDefault];
  progress.progressTintColor = C_ACCENT; progress.trackTintColor = C_LINE; progress.progress = 0;
  currentLbl = [self label:@"" size:13 weight:UIFontWeightRegular color:C_MUTED]; currentLbl.numberOfLines = 2;
  scoreLbl = [self label:@"" size:34 weight:UIFontWeightHeavy color:C_GOOD]; scoreLbl.numberOfLines = 1;
  scoreLbl.adjustsFontSizeToFitWidth = YES; scoreLbl.minimumScaleFactor = 0.5;
  behindLbl = [self label:@"" size:13 weight:UIFontWeightRegular color:nil];
  behindLbl.font = [UIFont monospacedSystemFontOfSize:13 weight:UIFontWeightRegular];
  behindLbl.lineBreakMode = NSLineBreakByTruncatingTail;
  [behindLbl setContentCompressionResistancePriority:UILayoutPriorityDefaultLow forAxis:UILayoutConstraintAxisVertical];
  UIView *spring = [UIView new];
  [spring setContentHuggingPriority:UILayoutPriorityDefaultLow forAxis:UILayoutConstraintAxisVertical];
  UILabel *foot = [self label:@"Published by kixel.ai. Results are community measurements, not official rind benchmarks." size:11 weight:UIFontWeightRegular color:C_MUTED];
  UIStackView *results = [self card:@[statusLbl, picksLbl, progress, currentLbl, scoreLbl, behindLbl, spring, foot]];
  [results setContentHuggingPriority:UILayoutPriorityDefaultLow forAxis:UILayoutConstraintAxisVertical];
  [results setContentCompressionResistancePriority:UILayoutPriorityDefaultLow forAxis:UILayoutConstraintAxisVertical];
  resultsCard = results;

  body = [[UIStackView alloc] initWithArrangedSubviews:@[leftCol, results]];
  body.spacing = 12;
  [header setContentHuggingPriority:UILayoutPriorityRequired forAxis:UILayoutConstraintAxisVertical];
  [leftCol setContentHuggingPriority:UILayoutPriorityDefaultHigh forAxis:UILayoutConstraintAxisVertical];
  // When a short screen can't fit everything, the run panel gives way first,
  // then the picker (its chips scroll inside it), and never the run controls.
  [run setContentCompressionResistancePriority:UILayoutPriorityRequired forAxis:UILayoutConstraintAxisVertical];
  UIStackView *root = [[UIStackView alloc] initWithArrangedSubviews:@[header, body, run]];
  root.axis = UILayoutConstraintAxisVertical; root.spacing = 10; root.translatesAutoresizingMaskIntoConstraints = NO;
  [self.view addSubview:root];
  UILayoutGuide *g = self.view.safeAreaLayoutGuide;
  [NSLayoutConstraint activateConstraints:@[
    [root.topAnchor constraintEqualToAnchor:g.topAnchor constant:12],
    [root.bottomAnchor constraintEqualToAnchor:g.bottomAnchor constant:-12],
    [root.leadingAnchor constraintEqualToAnchor:g.leadingAnchor constant:20],
    [root.trailingAnchor constraintEqualToAnchor:g.trailingAnchor constant:-20],
  ]];
  [self arrange:self.view.bounds.size];

  [NSNotificationCenter.defaultCenter addObserver:self selector:@selector(didEnterBackground:)
                                             name:UIApplicationDidEnterBackgroundNotification object:nil];
  [self findCollector];
  dispatch_async(dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0), ^{
    NSDictionary *cat = JSON(devbench_catalog_json());
    dispatch_async(dispatch_get_main_queue(), ^{ [self loaded:cat]; });
  });
}

// Like Android, wide screens put setup beside results; compact screens show status first.
- (void)arrange:(CGSize)size {
  isWide = size.width >= 600;
  isShort = size.height < 500;
  deviceLbl.hidden = isShort;
  [body removeArrangedSubview:resultsCard];
  [body insertArrangedSubview:resultsCard atIndex:isWide ? 1 : 0];
  [self foldPicker];
  body.axis = isWide ? UILayoutConstraintAxisHorizontal : UILayoutConstraintAxisVertical;
  body.distribution = isWide ? UIStackViewDistributionFillEqually : UIStackViewDistributionFill;
  body.alignment = UIStackViewAlignmentFill;
}

- (void)traitCollectionDidChange:(UITraitCollection *)previous {
  [super traitCollectionDidChange:previous];
  if (!resultsCard || ![self.traitCollection hasDifferentColorAppearanceComparedToTraitCollection:previous]) return;
  for (UIView *card in @[pickCard, runCard, resultsCard, collectorCard])
    card.layer.borderColor = [C_LINE resolvedColorWithTraitCollection:self.traitCollection].CGColor;
  for (UIButton *chip in libChips.allValues) [self paintChip:chip];
  for (UIButton *chip in secChips.allValues) [self paintChip:chip];
  if (moreChip) [self paintChip:moreChip];
}
- (void)viewWillTransitionToSize:(CGSize)size withTransitionCoordinator:(id<UIViewControllerTransitionCoordinator>)c {
  [super viewWillTransitionToSize:size withTransitionCoordinator:c];
  [c animateAlongsideTransition:^(id<UIViewControllerTransitionCoordinatorContext> ctx) { [self arrange:size]; } completion:nil];
}

// iOS hides a scroll indicator until the view scrolls, so when chips are out
// of view, flash it once per picker height to show there are more.
- (void)viewDidLayoutSubviews {
  [super viewDidLayoutSubviews];
  CGFloat h = pickScroll.bounds.size.height;
  BOOL more = !pickCard.hidden && h > 0 && pickScroll.contentSize.height > h + 0.5;
  if (more && h != flashedFor) { flashedFor = h; [pickScroll flashScrollIndicators]; }
  if (!more) flashedFor = 0;
}

// Narrow screens have room for the picker or a run's results, not both: the
// picker shows until Start, then folds into one line until Clear.
- (void)foldPicker {
  BOOL fold = showingRun && !isWide;
  pickCard.hidden = fold; picksLbl.hidden = !fold;
  // Keep the picker reachable on short screens. Delivery stays accessible in Details.
  collectorCard.hidden = fold || isShort;
}
- (BOOL)compact { return self.view.bounds.size.width < 500; }

#pragma mark - catalog

- (void)loaded:(NSDictionary *)cat {
  if (![cat isKindOfClass:NSDictionary.class] || cat[@"error"]) {
    catalog = nil;
    deviceLbl.text = @"Could not read the list of tests.";
    statusLbl.text = @"Could not load tests";
    statusLbl.textColor = C_BAD;
    id failure = [cat isKindOfClass:NSDictionary.class] ? cat[@"error"] : nil;
    if ([failure isKindOfClass:NSString.class]) currentLbl.text = failure;
    if (ArgOn(@"autostart")) RunLine(@{@"started": @NO, @"reason": @"the list of tests couldn't be read"});
    return;
  }
  catalog = cat;
  NSDictionary *d = cat[@"device"];
  NSString *sha = [cat[@"rind_commit"] length] > 12 ? [cat[@"rind_commit"] substringToIndex:12] : cat[@"rind_commit"];
  // Only the fields this device reports.
  NSMutableArray *parts = [NSMutableArray new];
  for (NSString *k in @[@"product", @"cpu", @"os"]) {
    id v = d[k];
    if ([v isKindOfClass:NSString.class] && [v length] && ![v isEqual:@"unknown"]) [parts addObject:v];
  }
  if (sha.length) [parts addObject:[@"rind " stringByAppendingString:sha]];
  [parts addObject:[NSString stringWithFormat:@"%lu rows", (unsigned long)[cat[@"rows"] count]]];
  [parts addObject:[cat[@"openssl"] boolValue] ? @"OpenSSL built in" : @"no OpenSSL in this build"];
  deviceLbl.text = [parts componentsJoinedByString:@" · "];
  NSMutableDictionary *lc = [NSMutableDictionary new], *sc = [NSMutableDictionary new];
  for (NSDictionary *r in cat[@"rows"]) { lc[r[@"library"]] = @([lc[r[@"library"]] intValue] + 1); sc[r[@"section"]] = @([sc[r[@"section"]] intValue] + 1); }
  NSSet *wantLibs = ArgList(@"libraries"), *wantSecs = ArgList(@"sections");
  for (NSString *l in cat[@"libraries"]) {
    UIButton *b = [self chip:l on:!wantLibs.count || [wantLibs containsObject:l] enabled:YES]; libChips[l] = b; [libFlow addSubview:b];
  }
  // rind-bench's extra rows ("More: <file>", off by default) share one chip, so the screen never has to scroll.
  NSMutableArray *more = [NSMutableArray new];
  BOOL moreOn = NO;
  for (NSString *s in cat[@"sections"]) {
    int n = [sc[s] intValue];
    if ([s hasPrefix:@"More: "]) { if (n > 0) { [more addObject:s]; moreOn |= [wantSecs containsObject:s]; } continue; }
    UIButton *b = [self chip:s on:n > 0 && (!wantSecs.count || [wantSecs containsObject:s]) enabled:n > 0]; secChips[s] = b; [secFlow addSubview:b];
  }
  moreSections = more;
  if (more.count) {
    moreChip = [self chip:[NSString stringWithFormat:@"+ %lu more groups", (unsigned long)more.count] on:moreOn enabled:YES];
    [secFlow addSubview:moreChip];
  }
  [libFlow invalidateIntrinsicContentSize]; [secFlow invalidateIntrinsicContentSize];
  [self ready];
  [self reportLayout:@"ready"];
  // -autostart waits a moment, so a runner can capture the picker before the run.
  if (ArgOn(@"autostart")) {
    if (launchBackgrounded) {
      RunLine(@{@"started": @NO, @"reason": @"the app left the foreground"});
      return;
    }
    autostartQueued = YES; pickedSinceQueued = NO;
    autostartDeadline = Uptime() + 6;
    // The launch's own -libraries, -sections and -preset, fixed now: what it leaves out is the list's
    // defaults (every library; every group with rows but the More ones), as the picker's first load has it,
    // so a chip or preset tapped during the wait changes only a run started by hand.
    NSArray<NSString *> *libs = ArgNames(@"libraries"), *secs = ArgNames(@"sections");
    if (!libs.count) libs = [cat[@"libraries"] copy] ?: @[];
    if (!secs.count) {
      NSMutableArray *d = [NSMutableArray new];
      for (NSString *s in cat[@"sections"]) if ([sc[s] intValue] > 0 && ![s hasPrefix:@"More: "]) [d addObject:s];
      secs = d;
    }
    NSNumber *full = @([Arg(@"preset") isEqual:@"full"]);
    dispatch_after(dispatch_time(DISPATCH_TIME_NOW, (int64_t)(3 * NSEC_PER_SEC)), dispatch_get_main_queue(), ^{
      if (!self->autostartQueued) return;  // a run started by hand while it waited took its place
      self->autostartQueued = NO;
      // They go to the native start as given, so a name the picker lacks still reaches the library's check.
      self->agree.on = YES; [self agreeChanged];
      self->autostartRun = YES;
      [self startWithLibs:libs secs:secs full:full];
    });
  }
}

// One machine-readable line saying whether the screen fits, for a device
// runner checking "no scrolling" without a person looking:
//   RINDBENCH_LAYOUT {"phase":"ready","w":390,"h":844,"wide":false,"folded":false,"fits":true,"clipped":[]}
// fits: the run controls are whole and on screen, and the run panel shows its
// status (and score, once there is one). "picker" in clipped means some chips
// are out of view and scroll inside the picker, which a short screen allows.
- (void)reportLayout:(NSString *)phase {
  dispatch_after(dispatch_time(DISPATCH_TIME_NOW, (int64_t)(0.6 * NSEC_PER_SEC)), dispatch_get_main_queue(), ^{
    [self.view layoutIfNeeded];
    UIView *root = self.view;
    CGFloat bottom = CGRectGetMaxY(root.safeAreaLayoutGuide.layoutFrame) + 1;
    CGFloat (^maxY)(UIView *) = ^CGFloat(UIView *v) { return CGRectGetMaxY([v convertRect:v.bounds toView:root]); };
    BOOL (^whole)(UIView *) = ^BOOL(UIView *v) {
      CGFloat need = [v systemLayoutSizeFittingSize:CGSizeMake(v.bounds.size.width, 0)
                      withHorizontalFittingPriority:UILayoutPriorityRequired
                            verticalFittingPriority:UILayoutPriorityFittingSizeLevel].height;
      return need <= v.bounds.size.height + 1;
    };
    BOOL (^shown)(UIView *) = ^BOOL(UIView *v) {
      CGFloat need = [v sizeThatFits:CGSizeMake(v.bounds.size.width, CGFLOAT_MAX)].height;
      return !v.hidden && v.bounds.size.height + 1 >= need && maxY(v) <= maxY(self->resultsCard) + 1 && maxY(v) <= bottom;
    };
    NSMutableArray *clipped = [NSMutableArray new];
    if (!whole(self->runCard) || maxY(self->runCard) > bottom) [clipped addObject:@"run controls"];
    UIScrollView *ps = self->pickScroll;
    if (!self->pickCard.hidden && ps.bounds.size.height < 44) [clipped addObject:@"picker access"];
    else if (!self->pickCard.hidden && (!whole(self->pickCard) || ps.contentSize.height > ps.bounds.size.height + 1)) [clipped addObject:@"picker"];
    if (self->statusLbl.text.length && !shown(self->statusLbl)) [clipped addObject:@"status"];
    if (self->scoreLbl.text.length && !shown(self->scoreLbl)) [clipped addObject:@"score"];
    BOOL fits = YES;
    for (NSString *c in clipped) if (![c isEqual:@"picker"]) fits = NO;
    NSDictionary *o = @{@"phase": phase, @"w": @((int)root.bounds.size.width), @"h": @((int)root.bounds.size.height),
                        @"wide": @(self->isWide), @"folded": @(self->pickCard.hidden), @"fits": @(fits), @"clipped": clipped};
    NSData *js = [NSJSONSerialization dataWithJSONObject:o options:NSJSONWritingSortedKeys error:nil];
    NSString *line = [@"RINDBENCH_LAYOUT " stringByAppendingString:[[NSString alloc] initWithData:js encoding:NSUTF8StringEncoding]];
    // stderr reaches `devicectl … --console`; NSLog reaches the device log.
    fprintf(stderr, "%s\n", line.UTF8String); fflush(stderr);
    NSLog(@"%@", line);
  });
}

- (void)ready {
  [self updateStartButton];
  statusLbl.text = @"Ready";
  statusLbl.textColor = C_ACCENT;
  progress.progress = 0;
  currentLbl.text = [NSString stringWithFormat:@"%lu report operations have no row on this platform.", (unsigned long)[catalog[@"operations_without_rows"] count]];
  scoreLbl.text = @""; behindLbl.text = @"";
}

- (void)chipTapped:(UIButton *)b {
  if (running) return;
  b.selected = !b.selected; [self paintChip:b];
  lastLibs = nil; lastSecs = nil;  // a picked selection, even one back where it was, runs as the picker shows it
  pickedSinceQueued = YES;
}

- (void)showDetails {
  NSString *message = [NSString stringWithFormat:@"%@\n\nBenchmark suite: rind-bench\n%@",
                       deviceLbl.text, collectorLbl.text];
  UIAlertController *details = [UIAlertController alertControllerWithTitle:@"Details" message:message
                                                           preferredStyle:UIAlertControllerStyleAlert];
  [details addAction:[UIAlertAction actionWithTitle:@"OK" style:UIAlertActionStyleDefault handler:nil]];
  [self presentViewController:details animated:YES completion:nil];
}

- (void)openBattlePage:(NSString *)code {
  if (running || collectorPending) return;
  NSString *root = @"https://moq-bench.dev/bench/battle/";
  NSURL *url = [NSURL URLWithString:code.length ? [NSString stringWithFormat:@"%@%@/", root, code] : root];
  [UIApplication.sharedApplication openURL:url options:@{} completionHandler:nil];
}

- (void)showContender {
  if (running || collectorPending) return;
  if (autostartQueued) {
    autostartQueued = NO;
    RunLine(@{@"started": @NO, @"reason": @"Contender was opened"});
  }
  UIAlertController *battle = [UIAlertController alertControllerWithTitle:@"Contender"
      message:@"Enter a six-character battle code to join or watch in your browser. Leave it blank to start a new battle."
      preferredStyle:UIAlertControllerStyleAlert];
  [battle addTextFieldWithConfigurationHandler:^(UITextField *field) {
    field.placeholder = @"Battle code";
    field.accessibilityLabel = @"Battle code";
    field.autocapitalizationType = UITextAutocapitalizationTypeAllCharacters;
    field.autocorrectionType = UITextAutocorrectionTypeNo;
    field.spellCheckingType = UITextSpellCheckingTypeNo;
  }];
  [battle addAction:[UIAlertAction actionWithTitle:@"Cancel" style:UIAlertActionStyleCancel handler:nil]];
  UITextField *field = battle.textFields.firstObject;
  __weak UITextField *codeField = field;
  UIAlertAction *open = [UIAlertAction actionWithTitle:@"Open in browser" style:UIAlertActionStyleDefault
      handler:^(UIAlertAction *action) {
    NSString *code = BattleCode(codeField.text);
    if (code != nil) [self openBattlePage:code];
  }];
  [field addAction:[UIAction actionWithHandler:^(__kindof UIAction *action) {
    UITextField *sender = (UITextField *)action.sender;
    open.enabled = BattleCode(sender.text) != nil;
  }] forControlEvents:UIControlEventEditingChanged];
  [battle addAction:open];
  [self presentViewController:battle animated:YES completion:nil];
}

- (void)showConsent {
  UIAlertController *a = [UIAlertController alertControllerWithTitle:@"Before you start" message:[@"Benchmark suite: rind-bench.\n\n" stringByAppendingString:kConsent] preferredStyle:UIAlertControllerStyleAlert];
  [a addAction:[UIAlertAction actionWithTitle:@"OK" style:UIAlertActionStyleDefault handler:nil]];
  [self presentViewController:a animated:YES completion:nil];
}

// The collector fills itself in from the address baked in at build time (BenchHost/BenchPort),
// or from -host/-port at launch; shown, never typed.
- (NSString *)colHost { NSString *h = Arg(@"host"); return h.length ? h : [NSBundle.mainBundle objectForInfoDictionaryKey:@"BenchHost"]; }
- (NSNumber *)colPort {
  NSString *argument = Arg(@"port");
  id value = argument ?: [NSBundle.mainBundle objectForInfoDictionaryKey:@"BenchPort"];
  NSString *text = [value isKindOfClass:NSString.class] ? value
      : [value respondsToSelector:@selector(stringValue)] ? [value stringValue] : nil;
  if (!text.length || text.length > 5) return nil;
  int port = 0;
  for (NSUInteger i = 0; i < text.length; i++) {
    unichar digit = [text characterAtIndex:i];
    if (digit < '0' || digit > '9') return nil;
    port = port * 10 + digit - '0';
  }
  return port > 0 && port <= 65535 ? @(port) : nil;
}
- (void)findCollector {
  NSString *host = [self colHost];
  NSNumber *port = [self colPort];
  collectorLbl.text = host.length && port
      ? [NSString stringWithFormat:@"%@:%@ checked at Start; also saved on this device", host, port]
      : @"Saved on this device (no collector in this build)";
  collectorLbl.textColor = C_MUTED;
}

#pragma mark - run

- (void)updateStartButton {
  contenderBtn.enabled = !collectorPending && !running;
  startBtn.enabled = agree.on && catalog && !collectorPending && !running;
  startBtn.alpha = startBtn.enabled ? 1 : 0.4;
}

- (void)endCollectorProbe {
  collectorPending = NO;
  collectorProbe.canceled = YES;
  collectorProbe = nil;
  collectorTicket++;
  SetTitle(startBtn, startTitleBeforeProbe);
  stopBtn.hidden = YES;
  [self updateStartButton];
}

- (void)cancelCollectorProbe {
  if (!collectorPending) return;
  [self endCollectorProbe];
  if (autostartRun) RunLine(@{@"started": @NO, @"reason": @"collector wait canceled"});
  autostartRun = NO;
}

- (void)didEnterBackground:(NSNotification *)notification {
  launchBackgrounded = YES;
  if (autostartQueued) {
    autostartQueued = NO;
    RunLine(@{@"started": @NO, @"reason": @"the app left the foreground"});
  }
  [self cancelCollectorProbe];
}

- (void)agreeChanged {
  if (!agree.on) [self cancelCollectorProbe];
  [self updateStartButton];
}

- (void)setPicking:(BOOL)en {
  for (UIButton *b in libFlow.subviews) b.userInteractionEnabled = en;
  for (UIButton *b in secFlow.subviews) b.userInteractionEnabled = en;
  preset.enabled = en; agree.enabled = en;
}

- (void)clearTapped {
  if (running) return;
  [self cancelCollectorProbe];
  agree.on = NO; clearBtn.hidden = YES;
  lastPicker = nil; lastLibs = nil; lastSecs = nil;  // back at the picker: only Run again reuses the last names
  SetTitle(startBtn, @"Start"); startBtn.hidden = NO;
  showingRun = NO; [self foldPicker];
  [self setPicking:YES]; [self agreeChanged]; [self ready]; [self findCollector];
}

- (void)startTapped { autostartRun = NO; [self startWithLibs:nil secs:nil full:nil]; }

// Starts a run of the picker's selection and preset, or, for an autostart, of its launch's (nil keeps the
// picker's, or the preset control's).
- (void)startWithLibs:(NSArray<NSString *> *)wantLibs secs:(NSArray<NSString *> *)wantSecs full:(NSNumber *)wantFull {
  if (!agree.on || !catalog || collectorPending || running) return;
  if (autostartQueued) {
    RunLine(@{@"started": @NO, @"reason": @"a start by hand took its place"});
    autostartQueued = NO;
  }
  NSMutableArray *libs = [NSMutableArray new], *secs = [NSMutableArray new];
  for (NSString *k in libChips) if (libChips[k].selected) [libs addObject:k];
  for (NSString *k in secChips) if (secChips[k].selected) [secs addObject:k];
  if (moreChip.selected) [secs addObjectsFromArray:moreSections];
  NSArray<NSSet *> *picker = @[[NSSet setWithArray:libs], [NSSet setWithArray:secs]];
  if (!wantLibs && !wantSecs && lastLibs && [picker isEqualToArray:lastPicker]) {
    libs = [lastLibs mutableCopy]; secs = [lastSecs mutableCopy];
  }
  if (wantLibs.count) libs = [wantLibs mutableCopy];
  if (wantSecs.count) secs = [wantSecs mutableCopy];
  if (!libs.count || !secs.count) {
    statusLbl.text = @"Pick at least one library and one operation";
    if (autostartRun) RunLine(@{@"started": @NO, @"reason": libs.count ? @"no group is picked" : @"no library is picked"});
    autostartRun = NO;
    return;
  }
  BOOL full = wantFull ? wantFull.boolValue : preset.selectedSegmentIndex == 1;
  NSString *docs = NSSearchPathForDirectoriesInDomains(NSDocumentDirectory, NSUserDomainMask, YES).firstObject;
  NSDictionary *cfg = @{
    @"libraries": libs, @"sections": secs, @"rounds": @(full ? 3 : 1), @"samples": @(full ? 10 : 5),
    @"sample_ms": @(full ? 100 : 50), @"warm_ms": @(full ? 300 : 150), @"out_dir": docs, @"label": @"ipad",
  };
  NSString *host = [self colHost];
  NSNumber *port = [self colPort];
  NSData *js = [NSJSONSerialization dataWithJSONObject:cfg options:0 error:nil];
  NSString *config = [[NSString alloc] initWithData:js encoding:NSUTF8StringEncoding];
  BOOL collectorConfigured = host.length && port;
  void (^start)(int) = ^(int fd) {
    [self startConfig:config collector:fd configured:collectorConfigured picker:picker
                 libs:libs secs:secs full:full launchSelection:wantLibs != nil];
  };
  NSTimeInterval deadline = autostartRun ? autostartDeadline : Uptime() + 6;
  if (!host.length || !port || collectorWorkerBusy || Uptime() >= deadline) {
    start(-1);
    return;
  }
  collectorPending = YES;
  collectorWorkerBusy = YES;
  NSUInteger ticket = ++collectorTicket;
  CollectorProbe *probe = [CollectorProbe new];
  collectorProbe = probe;
  startTitleBeforeProbe = startBtn.configuration.title;
  SetTitle(startBtn, @"Finding collector…");
  stopBtn.hidden = NO;
  stopBtn.enabled = YES;
  [self updateStartButton];
  dispatch_after(dispatch_time(DISPATCH_TIME_NOW, (int64_t)(MAX(0, deadline - Uptime()) * NSEC_PER_SEC)),
                 dispatch_get_main_queue(), ^{
    if (self->collectorTicket != ticket) return;
    [self endCollectorProbe];
    start(-1);
  });
  dispatch_async(dispatch_get_global_queue(QOS_CLASS_UTILITY, 0), ^{
    int fd = ConnectCollector(host, port, deadline, probe);
    dispatch_async(dispatch_get_main_queue(), ^{
      self->collectorWorkerBusy = NO;
      if (self->collectorTicket != ticket) {
        if (fd >= 0) close(fd);
        return;
      }
      [self endCollectorProbe];
      if (fd >= 0 && Uptime() >= deadline) {
        close(fd);
        start(-1);
      } else {
        start(fd);
      }
    });
  });
}

- (void)startConfig:(NSString *)config collector:(int)fd configured:(BOOL)configured
              picker:(NSArray<NSSet *> *)picker
               libs:(NSArray<NSString *> *)libs secs:(NSArray<NSString *> *)secs
               full:(BOOL)full launchSelection:(BOOL)launchSelection {
  if (!config || devbench_start_with_collector(config.UTF8String, fd) != 0) {
    if (!config && fd >= 0) close(fd);
    NSDictionary *st = JSON(devbench_status_json());
    statusLbl.text = [NSString stringWithFormat:@"Could not start: %@", st[@"start_error"]];
    statusLbl.textColor = C_BAD;
    if (autostartRun) RunLine(@{@"started": @NO, @"reason": [NSString stringWithFormat:@"the native start refused it: %@", st[@"start_error"] ?: @""]});
    autostartRun = NO;
    return;
  }
  if (autostartRun) {
    // The rows the library picked as it accepted the start: the libraries and groups that run, and those
    // named that have no row.
    NSDictionary *st = JSON(devbench_status_json());
    RunLine(@{@"started": @YES, @"start": st[@"acked_start"] ?: @0, @"preset": full ? @"full" : @"quick",
              @"libraries": st[@"libraries_run"] ?: @[], @"libraries_missing": st[@"libraries_missing"] ?: @[],
              @"sections": st[@"sections_run"] ?: @[], @"sections_missing": st[@"sections_missing"] ?: @[]});
    autostartRun = NO;
  }
  // An autostart's names stand for the picker in a rerun only if nobody touched a chip while it waited.
  if (launchSelection && pickedSinceQueued) { lastPicker = nil; lastLibs = nil; lastSecs = nil; }
  else { lastPicker = picker; lastLibs = [libs copy]; lastSecs = [secs copy]; }
  UIApplication.sharedApplication.idleTimerDisabled = YES;
  startBtn.hidden = YES; clearBtn.hidden = YES; stopBtn.hidden = NO; stopBtn.enabled = YES; running = YES;
  [self updateStartButton];
  [self setPicking:NO];
  // What the library picked as it accepted the start, not what was asked for.
  NSDictionary *acked = JSON(devbench_status_json());
  picksLbl.text = [NSString stringWithFormat:@"%@ · %lu libraries · %lu groups", full ? @"Full" : @"Quick",
      (unsigned long)[acked[@"libraries_run"] count], (unsigned long)[acked[@"sections_run"] count]];
  showingRun = YES; [self foldPicker];
  statusLbl.text = @"Starting…"; scoreLbl.text = @""; behindLbl.text = @"";
  statusLbl.textColor = C_ACCENT;
  collectorLbl.text = fd >= 0 ? @"Sending to collector and saved on this device"
                               : configured ? @"Collector unavailable; saving on this device"
                                            : @"Saved on this device";
  collectorLbl.textColor = fd >= 0 ? C_GOOD : C_MUTED;
  [timer invalidate];
  timer = [NSTimer scheduledTimerWithTimeInterval:1.0 repeats:YES block:^(NSTimer *t) { [self poll]; }];
  [self reportLayout:@"run"];
}

- (void)stopTapped {
  if (collectorPending) {
    [self cancelCollectorProbe];
    return;
  }
  devbench_stop();
  stopBtn.enabled = NO;
  statusLbl.text = @"Stopping after the current row…";
}

- (void)poll {
  NSDictionary *s = JSON(devbench_status_json());
  running = [s[@"running"] boolValue];
  NSString *thermal = @[@"nominal", @"fair", @"serious", @"critical"][MIN(3, (NSInteger)NSProcessInfo.processInfo.thermalState)];
  double done = [s[@"done"] doubleValue], total = MAX(1, [s[@"total"] doubleValue]);
  progress.progress = done / total;
  NSString *sink = s[@"sink"];
  if ([sink isEqual:@"lost"] || [sink isEqual:@"unreachable"]) {
    collectorLbl.text = @"Collector unavailable; saving on this device";
    collectorLbl.textColor = C_MUTED;
  }
  if (running && !s[@"run_start"]) {
    statusLbl.text = @"Starting…";  // accepted, no counters yet
  } else if (running) {
    statusLbl.text = [NSString stringWithFormat:@"Running %@ of %@ · round %@ of %@", s[@"done"], s[@"total"], s[@"round"], s[@"rounds"]];
    currentLbl.text = [NSString stringWithFormat:@"%@\nerrors %@ · %@ report events (%@) · thermal %@", s[@"current"] ?: @"", s[@"errors"], s[@"lines"], s[@"sink"], thermal];
  } else if ([s[@"error"] length]) {
    // A run that failed, as one whose thread panicked, says so rather than Finished.
    statusLbl.text = [NSString stringWithFormat:@"Run failed: %@", s[@"error"]];
    statusLbl.textColor = C_BAD;
    currentLbl.text = @"";
  } else {
    statusLbl.text = [NSString stringWithFormat:@"%@ · %@ rows in %.0f s", [s[@"stopped"] boolValue] ? @"Stopped" : @"Finished", s[@"done"], [s[@"elapsed_s"] doubleValue]];
    NSString *localError = [s[@"local_error"] isKindOfClass:NSString.class] ? s[@"local_error"] : nil;
    if (localError) {
      statusLbl.text = @"Could not save full results";
      statusLbl.textColor = C_BAD;
    }
    currentLbl.text = localError ?: [NSString stringWithFormat:@"errors %@ · %@ report events (%@) · thermal %@ · full timings saved on this device", s[@"errors"], s[@"lines"], s[@"sink"], thermal];
  }
  [self summarize:s[@"results"]];
  if (!running) {
    [timer invalidate]; timer = nil; UIApplication.sharedApplication.idleTimerDisabled = NO;
    startBtn.hidden = NO; SetTitle(startBtn, @"Run again"); stopBtn.hidden = YES; clearBtn.hidden = NO;
    [self setPicking:YES];
    [self updateStartButton];
    [self reportLayout:@"done"];
  }
}

// Per operation, the fastest library. The score counts the operations rind
// is fastest at; the list shows where it is not, worst first, as many as fit.
- (void)summarize:(NSDictionary *)res {
  NSMutableDictionary<NSString *, NSMutableDictionary *> *byOp = [NSMutableDictionary new];
  int errors = 0;
  for (NSString *id_ in res) {
    NSDictionary *r = res[id_];
    if ([r[@"t"] isEqual:@"error"]) { errors++; continue; }
    NSString *op = r[@"op"] ?: id_;
    if (!byOp[op]) byOp[op] = [NSMutableDictionary new];
    byOp[op][r[@"library"] ?: @"?"] = r[@"ns"];
  }
  int compared = 0, wins = 0;
  NSMutableArray *behind = [NSMutableArray new];
  for (NSString *op in byOp) {
    NSDictionary *libs = byOp[op]; NSNumber *rind = libs[@"rind"];
    if (!rind || libs.count < 2) continue;
    compared++;
    NSString *best = nil; double bestNs = DBL_MAX;
    for (NSString *l in libs) if ([libs[l] doubleValue] < bestNs) { bestNs = [libs[l] doubleValue]; best = l; }
    if ([best isEqual:@"rind"]) wins++;
    else [behind addObject:@{@"op": [op stringByReplacingOccurrencesOfString:@"/{lib}" withString:@""], @"lib": best,
                              @"ratio": @(rind.doubleValue / bestNs), @"ns": rind}];
  }
  if (!compared) { scoreLbl.text = @""; behindLbl.text = errors ? [NSString stringWithFormat:@"%d rows failed so far", errors] : @""; return; }
  scoreLbl.text = [NSString stringWithFormat:@"rind fastest on %d of %d", wins, compared];
  scoreLbl.textColor = wins * 2 >= compared ? C_GOOD : C_AMBER;
  [behind sortUsingComparator:^NSComparisonResult(NSDictionary *a, NSDictionary *b) { return [b[@"ratio"] compare:a[@"ratio"]]; }];
  NSMutableAttributedString *out = [NSMutableAttributedString new];
  UIFont *mono = [UIFont monospacedSystemFontOfSize:13 weight:UIFontWeightRegular];
  if (behind.count)
    [out appendAttributedString:[[NSAttributedString alloc] initWithString:@"Where another library is faster\n"
      attributes:@{NSFontAttributeName: [UIFont systemFontOfSize:13 weight:UIFontWeightBold], NSForegroundColorAttributeName: C_MUTED}]];
  for (NSDictionary *b in behind) {
    NSString *line = [NSString stringWithFormat:@"%.2f×  %@  (vs %@, rind %@)\n", [b[@"ratio"] doubleValue], b[@"op"], b[@"lib"], Fmt([b[@"ns"] doubleValue])];
    [out appendAttributedString:[[NSAttributedString alloc] initWithString:line
      attributes:@{NSFontAttributeName: mono, NSForegroundColorAttributeName: [b[@"ratio"] doubleValue] > 1.10 ? C_BAD : C_TEXT}]];
  }
  if (errors)
    [out appendAttributedString:[[NSAttributedString alloc] initWithString:[NSString stringWithFormat:@"%d rows failed; see the saved results\n", errors]
      attributes:@{NSFontAttributeName: mono, NSForegroundColorAttributeName: C_BAD}]];
  behindLbl.attributedText = out;
}
@end

@interface AppDelegate : UIResponder <UIApplicationDelegate>
@property (nonatomic, strong) UIWindow *window;
@end
@implementation AppDelegate
- (BOOL)application:(UIApplication *)app didFinishLaunchingWithOptions:(NSDictionary *)o {
  self.window = [[UIWindow alloc] initWithFrame:UIScreen.mainScreen.bounds];
  self.window.rootViewController = [VC new];
  [self.window makeKeyAndVisible];
  return YES;
}
@end

int main(int argc, char *argv[]) {
  // Before UIApplicationMain starts any thread: setenv is not thread safe.
  devbench_apply_denies();
  @autoreleasepool {
    NSString *keys = [NSBundle.mainBundle.resourcePath stringByAppendingPathComponent:@"keys"];
    devbench_set_keys_dir(keys.UTF8String);
    return UIApplicationMain(argc, argv, nil, NSStringFromClass([AppDelegate class]));
  }
}
