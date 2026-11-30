package ai.kixel.rindbench;

import android.app.Activity;
import android.content.Context;
import android.content.Intent;
import android.graphics.Typeface;
import android.os.ParcelFileDescriptor;
import android.os.Build;
import android.os.Bundle;
import android.os.CancellationSignal;
import android.os.Handler;
import android.os.Looper;
import android.view.Gravity;
import android.view.View;
import android.view.ViewGroup;
import android.view.WindowManager;
import android.widget.Button;
import android.widget.CheckBox;
import android.widget.CompoundButton;
import android.widget.ImageButton;
import android.widget.ImageView;
import android.widget.LinearLayout;
import android.widget.ProgressBar;
import android.widget.ScrollView;
import android.widget.Switch;
import android.widget.TextView;

import org.json.JSONArray;
import org.json.JSONObject;

import android.system.ErrnoException;
import android.system.Os;
import android.system.OsConstants;
import android.system.StructPollfd;

import java.io.FileDescriptor;
import java.io.File;
import java.net.Inet6Address;
import java.net.InetAddress;
import java.net.NetworkInterface;
import java.net.SocketException;
import java.net.UnknownHostException;
import java.util.ArrayList;
import java.util.Iterator;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.TreeMap;
import java.util.concurrent.CountDownLatch;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.concurrent.atomic.AtomicReference;

/**
 * Bench page. Compact width: one scrolling column with consent and Start
 * pinned at the bottom. Medium/expanded width (phone landscape, tablets):
 * two panes, test setup on the left; collector, run status, consent and
 * Start on the right. Panes scroll, so large font sizes wrap instead of
 * truncating, and consent and Start stay pinned and visible.
 */
final class BenchView extends LinearLayout {
    private final Activity host;
    private final Handler ui = new Handler(Looper.getMainLooper());
    private final LinearLayout leftPane, rightPane, colA, colB, footer, testsBlock;
    private final ScrollView scrollA, scrollB;
    private TextView timingHint, statusTitle, statusLbl, resultsTeaser;
    private Theme.Row collector, libsRow, groupsRow, consentRow;
    private LinearLayout statusCard, statusHeader;
    private Button quickBtn, fullBtn;
    private boolean fullPreset;
    private Switch agree;
    private ImageButton shareBtn;
    private Button startBtn, stopBtn, clearBtn, retryBtn, resultsBtn;
    private ProgressBar progress;
    private boolean running, collectorOK, catalogReady, localOnlyRun;
    private JSONObject catalog;
    private final Map<String, CompoundButton> libSw = new LinkedHashMap<>();
    private final Map<String, CompoundButton> secSw = new LinkedHashMap<>();
    private final List<View> libRows = new ArrayList<>(), groupRows = new ArrayList<>(), moreRows = new ArrayList<>();
    private String resultsText = "";
    private String detailsText = "Loading device and build details...";
    /** Null before Start, empty for a local-only run, or the endpoint handed to Rust. */
    private String runCollector;
    /** The key fixtures, copied and exported once per process; see the constructor. */
    private static String sharedKeysDir;
    /** The native run whose results the person cleared, so a recreated view doesn't bring them back. */
    private static String clearedRun = "";
    /** The collector a device-runner build was given by intent; a failed probe never forgets it. */
    private String runnerHost;
    private int runnerPort = Collector.PORT;
    private final Runnable poll = this::poll;
    private final boolean restored;
    /** Between the activity's onStart and onStop. */
    private boolean onScreen = true;
    /**
     * A device runner's launch (an intent with `autostart`, on a runner build) as it arrived: everything its
     * run takes, fixed then, so nothing that arrives later changes it.
     */
    private static final class Launch {
        /** The libraries and groups it names, or null where it names none: the list's defaults. */
        final List<String> libs, secs;
        final boolean full;
        /**
         * Its collector, resolved as it arrived: the `host` (and `port`) it gives; with no `host`, null, the
         * USB or built-in collector, whichever answers first; with a blank or unusable `host`, the collector
         * as it was then. {@code setsCollector}: it set the collector (any but the blank-host case).
         */
        final String host;
        final int port;
        final boolean setsCollector;

        Launch(Intent it, String currentHost, int currentPort) {
            libs = it.hasExtra("libraries") ? new ArrayList<>(csv(it.getStringExtra("libraries"))) : null;
            secs = it.hasExtra("sections") ? new ArrayList<>(csv(it.getStringExtra("sections"))) : null;
            full = "full".equals(it.getStringExtra("preset"));
            String h = it.getStringExtra("host");
            if (h != null) h = h.trim();
            int p = it.getIntExtra("port", Collector.PORT);
            if (h != null && !h.isEmpty() && p > 0 && p <= 65535) {
                host = h; port = p; setsCollector = true;
            } else if (it.hasExtra("host")) {
                host = currentHost; port = currentHost == null ? Collector.PORT : currentPort; setsCollector = false;
            } else {
                host = null; port = Collector.PORT; setsCollector = true;
            }
        }

        /** Where its run may send results, in order: its own collector, or the USB then the built-in one. */
        List<String[]> targets() {
            if (host != null) {
                List<String[]> t = new ArrayList<>();
                t.add(new String[]{host, String.valueOf(port), "set by adb"});
                return t;
            }
            return defaultTargets();
        }
    }

    /** The USB collector (`adb reverse`), then the built-in one, if the build has one. */
    private static List<String[]> defaultTargets() {
        List<String[]> c = new ArrayList<>();
        c.add(new String[]{"127.0.0.1", String.valueOf(Collector.PORT), "over USB"});
        if (Collector.HOST != null && !Collector.HOST.isEmpty())
            c.add(new String[]{Collector.HOST, String.valueOf(Collector.PORT), "over Wi-Fi"});
        return c;
    }

    /**
     * Numeric IPv4 or IPv6, or null when {@code host} is a name. Never asks DNS.
     * An IPv6 literal's hex letters are not a hostname.
     */
    private static InetAddress literalAddress(String host) {
        if (host == null) return null;
        String literal = host.trim();
        if (literal.startsWith("[") && literal.endsWith("]"))
            literal = literal.substring(1, literal.length() - 1);
        int zone = literal.indexOf('%');
        if (zone >= 0 && literal.indexOf(':') < 0) return null;
        String address = zone < 0 ? literal : literal.substring(0, zone);
        byte[] raw = address.indexOf(':') < 0 ? parseV4(address) : parseV6(address);
        if (raw == null) return null;
        try {
            if (zone < 0) return InetAddress.getByAddress(raw);
            String scope = literal.substring(zone + 1);
            if (scope.isEmpty()) return null;
            int index;
            try {
                index = Integer.parseInt(scope);
            } catch (NumberFormatException e) {
                NetworkInterface iface = NetworkInterface.getByName(scope);
                if (iface == null) return null;
                index = iface.getIndex();
            }
            return index > 0 ? Inet6Address.getByAddress(null, raw, index) : null;
        } catch (UnknownHostException | SocketException e) {
            return null;
        }
    }

    private static byte[] parseV4(String host) {
        String[] p = host.split("\\.", -1);
        if (p.length != 4) return null;
        byte[] b = new byte[4];
        for (String part : p) {
            if (part.isEmpty() || part.length() > 3) return null;
            int v = 0;
            for (int j = 0; j < part.length(); j++) {
                char c = part.charAt(j);
                if (c < '0' || c > '9') return null;
                v = v * 10 + (c - '0');
            }
            if (v > 255) return null;
        }
        for (int i = 0; i < 4; i++) {
            int v = Integer.parseInt(p[i]);
            b[i] = (byte) v;
        }
        return b;
    }

    /** {@code s} has no zone and contains a colon. */
    private static byte[] parseV6(String s) {
        if (s.isEmpty() || s.indexOf(":::") >= 0) return null;
        int dbl = s.indexOf("::");
        if (dbl != s.lastIndexOf("::")) return null;
        String left = dbl >= 0 ? s.substring(0, dbl) : s;
        String right = dbl >= 0 ? s.substring(dbl + 2) : "";
        int[] lg = v6Groups(left);
        int[] rg = v6Groups(right);
        if (lg == null || rg == null) return null;
        int total = lg.length + rg.length;
        if (dbl < 0) {
            if (total != 8) return null;
        } else if (total >= 8) {
            return null;
        }
        byte[] out = new byte[16];
        int i = 0;
        for (int g : lg) { out[i++] = (byte) (g >> 8); out[i++] = (byte) g; }
        if (dbl >= 0) i += 2 * (8 - total);
        for (int g : rg) { out[i++] = (byte) (g >> 8); out[i++] = (byte) g; }
        return i == 16 ? out : null;
    }

    private static int[] v6Groups(String side) {
        if (side.isEmpty()) return new int[0];
        String[] p = side.split(":", -1);
        int[] tmp = new int[p.length + 1];
        int n = 0;
        for (int i = 0; i < p.length; i++) {
            if (p[i].isEmpty()) return null;
            if (p[i].indexOf('.') >= 0) {
                if (i != p.length - 1) return null;
                byte[] v4 = parseV4(p[i]);
                if (v4 == null) return null;
                tmp[n++] = ((v4[0] & 255) << 8) | (v4[1] & 255);
                tmp[n++] = ((v4[2] & 255) << 8) | (v4[3] & 255);
            } else {
                if (p[i].length() > 4) return null;
                int v = 0;
                for (int k = 0; k < p[i].length(); k++) {
                    int d = Character.digit(p[i].charAt(k), 16);
                    if (d < 0) return null;
                    v = (v << 4) | d;
                }
                tmp[n++] = v;
            }
        }
        int[] g = new int[n];
        System.arraycopy(tmp, 0, g, 0, n);
        return g;
    }

    /** Whether an intent is a device runner's launch: `autostart`, on a runner build. */
    private static boolean isRunnerLaunch(Intent it) {
        return Collector.RUNNER && it != null && it.getBooleanExtra("autostart", false);
    }

    /**
     * The one launch waiting for its run, from its arrival until it starts or gets its started:false
     * outcome; a newer launch replaces it whole. {@link #autostart} is its run, once queued.
     */
    private Launch pending;
    private QueuedRun autostart;
    /** Whether the Bench tab is the one shown, as MainActivity's tab selection sets it. */
    private boolean tabShown = true;
    /** Set once the list of tests has loaded, so a launch before then waits for it. */
    private boolean loadedOnce;
    /**
     * The `libraries` and `sections` extras the list's first load preselects, each the latest given before
     * it loads (null where none was): a launch that names only one keeps the other's earlier value.
     */
    private String pickLibs, pickSecs;
    /**
     * pickLibs (pickSecs) is a restored picker's switches exactly, where an empty list means none, not the
     * defaults; an intent that gives that extra makes it a preselection again.
     */
    private boolean exactLibs, exactSecs;

    /**
     * `restored`: the activity is being recreated from saved state, after a
     * configuration change or after Android killed the process. Its launch
     * intent comes back with it, so a device runner's autostart must not fire
     * again; the native run state alone can't tell, since process death
     * clears it.
     */
    BenchView(Activity host, Intent intent, Bundle saved) {
        super(host);
        this.host = host;
        this.restored = saved != null;
        // A restored activity gets its old intent again: only a fresh launch asks for a run, but a restored
        // runner launch still sets the collector it gave, so runs by hand keep going there.
        if (restored) {
            // The collector, picker and preset as they were, from the saved state, which outlives the process and
            // is the only word on them: the intent Android restores with may be any earlier one, even a launch
            // turned away. Never a run.
            if (saved.getBoolean(KEY_COLLECTOR_SET)) useCollector(saved.getString(KEY_HOST), saved.getInt(KEY_PORT, Collector.PORT));
            pickLibs = saved.getString(KEY_LIBS);
            pickSecs = saved.getString(KEY_SECS);
            exactLibs = saved.getBoolean(KEY_EXACT + ".libraries");
            exactSecs = saved.getBoolean(KEY_EXACT + ".sections");
            fullPreset = saved.getBoolean(KEY_FULL);
        } else if (isRunnerLaunch(intent)) {
            // A run that outlived the last activity turns the launch away now, changing nothing.
            if (nativeStatus().optBoolean("running")) {
                notStarted("a run is going");
            } else {
                Launch l = new Launch(intent, null, Collector.PORT);
                if (l.setsCollector) useCollector(l.host, l.port);
                showLaunch(l);
                pending = l;
            }
        } else {
            preselect(intent);
        }
        setBackgroundColor(Theme.surface);
        setContentDescription("Bench page");
        int s2 = Theme.dpi(host, 8), s4 = Theme.dpi(host, 16);

        // Collector status: one quiet row, secondary to the run controls.
        retryBtn = Theme.button(host, "Retry", Theme.Btn.TEXT, null);
        retryBtn.setContentDescription("Retry collector connection");
        retryBtn.setOnClickListener(v -> findCollector());
        retryBtn.setVisibility(GONE);
        collector = Theme.row(host, "Checking collector…", null, "ic_cloud_off", retryBtn);
        Theme.type(collector.headline, Theme.Type.BODY_MEDIUM);
        Theme.type(collector.supporting, Theme.Type.BODY_SMALL);
        collector.view.setFocusable(true);

        // Test setup.
        testsBlock = new LinearLayout(host);
        testsBlock.setOrientation(VERTICAL);
        LinearLayout seg = new LinearLayout(host);
        seg.setOrientation(HORIZONTAL);
        seg.setPadding(s4, 0, s4, 0);
        seg.setContentDescription("Test length");
        quickBtn = Theme.segment(host, "Quick", 0, 2);
        fullBtn = Theme.segment(host, "Full", 1, 2);
        quickBtn.setOnClickListener(v -> { if (!running) { fullPreset = false; presetChanged(); } });
        fullBtn.setOnClickListener(v -> { if (!running) { fullPreset = true; presetChanged(); } });
        // MATCH_PARENT height keeps both halves the same height when one wraps or carries the check icon.
        seg.addView(quickBtn, new LayoutParams(0, LayoutParams.MATCH_PARENT, 1));
        seg.addView(fullBtn, new LayoutParams(0, LayoutParams.MATCH_PARENT, 1));
        testsBlock.addView(seg);
        timingHint = Theme.text(host, "", Theme.Type.BODY_SMALL, Theme.onSurfaceVariant);
        timingHint.setPadding(s4, Theme.dpi(host, 4), s4, s2);
        testsBlock.addView(timingHint);
        libsRow = Theme.row(host, "Libraries", null, null, chevron());
        Theme.clickable(libsRow.view, v -> openLibraries());
        groupsRow = Theme.row(host, "Operations", null, null, chevron());
        Theme.clickable(groupsRow.view, v -> openGroups());
        testsBlock.addView(libsRow.view);
        testsBlock.addView(groupsRow.view);

        // Run status card.
        statusCard = Theme.card(host);
        statusTitle = Theme.text(host, "Loading tests…", Theme.Type.TITLE_MEDIUM, Theme.primary);
        statusTitle.setTypeface(Typeface.create("sans-serif-condensed", Typeface.BOLD));
        statusTitle.setAccessibilityLiveRegion(ACCESSIBILITY_LIVE_REGION_POLITE);
        statusLbl = Theme.text(host, "", Theme.Type.BODY_MEDIUM, Theme.onSurfaceVariant);
        statusLbl.setVisibility(GONE);
        progress = Theme.progress(host);
        progress.setVisibility(GONE);
        progress.setContentDescription("Run progress");
        resultsTeaser = Theme.text(host, "", Theme.Type.BODY_SMALL, Theme.onPrimaryContainer);
        resultsTeaser.setTypeface(Typeface.MONOSPACE);
        resultsTeaser.setBackground(Theme.shape(Theme.primaryContainer, Theme.dp(host, 6)));
        resultsTeaser.setPadding(s2, s2, s2, s2);
        resultsTeaser.setVisibility(GONE);
        resultsBtn = Theme.button(host, "View results", Theme.Btn.TONAL, null);
        resultsBtn.setOnClickListener(v -> openResults());
        clearBtn = Theme.button(host, "Clear", Theme.Btn.TEXT, null);
        clearBtn.setContentDescription("Clear results");
        clearBtn.setOnClickListener(v -> clearTapped());
        resultsBtn.setVisibility(GONE);
        clearBtn.setVisibility(GONE);
        // Header: state and summary on the left, View results on the right so it
        // stays in view on short screens (phone landscape) without scrolling.
        statusHeader = new LinearLayout(host);
        statusHeader.setOrientation(HORIZONTAL);
        statusHeader.setGravity(Gravity.CENTER_VERTICAL);
        LinearLayout headText = new LinearLayout(host);
        headText.setOrientation(VERTICAL);
        headText.addView(statusTitle);
        LayoutParams sl = new LayoutParams(LayoutParams.MATCH_PARENT, LayoutParams.WRAP_CONTENT);
        sl.topMargin = Theme.dpi(host, 4);
        headText.addView(statusLbl, sl);
        statusHeader.addView(headText, new LayoutParams(0, LayoutParams.WRAP_CONTENT, 1));
        LayoutParams rb = new LayoutParams(LayoutParams.WRAP_CONTENT, LayoutParams.WRAP_CONTENT);
        rb.setMarginStart(s2);
        statusHeader.addView(resultsBtn, rb);
        statusCard.addView(statusHeader);
        LayoutParams pl = new LayoutParams(LayoutParams.MATCH_PARENT, Theme.dpi(host, 4));
        pl.topMargin = Theme.dpi(host, 12);
        statusCard.addView(progress, pl);
        LayoutParams tl = new LayoutParams(LayoutParams.MATCH_PARENT, LayoutParams.WRAP_CONTENT);
        tl.topMargin = Theme.dpi(host, 12);
        statusCard.addView(resultsTeaser, tl);
        LinearLayout acts = new LinearLayout(host);
        acts.setOrientation(HORIZONTAL);
        acts.setGravity(Gravity.CENTER_VERTICAL);
        acts.setGravity(Gravity.END | Gravity.CENTER_VERTICAL);
        acts.addView(clearBtn);
        LayoutParams al = new LayoutParams(LayoutParams.MATCH_PARENT, LayoutParams.WRAP_CONTENT);
        al.topMargin = Theme.dpi(host, 4);
        statusCard.addView(acts, al);

        // Footer: consent and Start, always on screen.
        footer = new LinearLayout(host);
        footer.setOrientation(VERTICAL);
        footer.setBackgroundColor(Theme.surface);
        footer.addView(Theme.divider(host));
        shareBtn = Theme.iconButton(host, "ic_info", "What's shared");
        shareBtn.setTooltipText("What's shared");
        shareBtn.setOnClickListener(v -> openShare());
        agree = Theme.switchM3(host, "Share timings and device info");
        agree.setOnCheckedChangeListener((v, on) -> {
            if (!on) cancelManualStart();
            agreeChanged();
        });
        consentRow = Theme.row(host, "Share timings and device info", null, null, shareBtn, agree);
        Theme.toggleRow(consentRow.view, agree, "Share timings and device info", Switch.class);
        footer.addView(consentRow.view);
        startBtn = Theme.button(host, "Start", Theme.Btn.FILLED, "ic_play");
        startBtn.setEnabled(false);
        startBtn.setOnClickListener(v -> startTapped());
        stopBtn = Theme.button(host, "Stop", Theme.Btn.TONAL, "ic_stop");
        stopBtn.setOnClickListener(v -> stopTapped());
        stopBtn.setVisibility(GONE);
        LayoutParams bl = new LayoutParams(LayoutParams.MATCH_PARENT, LayoutParams.WRAP_CONTENT);
        bl.leftMargin = bl.rightMargin = s4;
        bl.bottomMargin = s2;
        footer.addView(startBtn, bl);
        footer.addView(stopBtn, new LayoutParams(bl));

        colA = column();
        colB = column();
        scrollA = scroller(colA);
        scrollB = scroller(colB);
        leftPane = new LinearLayout(host);
        leftPane.setOrientation(VERTICAL);
        leftPane.addView(scrollA, new LayoutParams(LayoutParams.MATCH_PARENT, 0, 1));
        rightPane = new LinearLayout(host);
        rightPane.setOrientation(VERTICAL);
        rightPane.addView(scrollB, new LayoutParams(LayoutParams.MATCH_PARENT, 0, 1));

        onChromeRelayout();
        presetChanged();
        // A restored view takes everything from its saved state, nothing from the intent it comes back with.
        if (!restored) applyIntent(intent);
        findCollector();
        ui.postDelayed(() -> { if (!running && !collectorOK) findCollector(); }, 4000);
        new Thread(() -> {
            // Once per process: a run outlives its activity, and a recreated view must not rewrite the
            // key files that run reads.
            synchronized (BenchView.class) {
                if (sharedKeysDir == null) {
                    try {
                        String keys = copyKeys();
                        Native.setKeysDir(keys);
                        sharedKeysDir = keys;
                    } catch (java.io.IOException e) {
                        ui.post(() -> {
                            if (disposed) return;
                            catalogFailed();
                            setBody("Could not prepare the bundled TLS fixtures.");
                        });
                        android.util.Log.e("RindBench", "Could not copy the bundled TLS fixtures", e);
                        return;
                    }
                }
            }
            String cat = Native.catalog();
            ui.post(() -> loaded(cat));
        }, "devbench-catalog").start();
    }

    private ImageView chevron() {
        ImageView v = Theme.iconView(host, "ic_chevron_right", Theme.onSurfaceVariant);
        v.setLayoutParams(new LayoutParams(Theme.dpi(host, 24), Theme.dpi(host, 24)));
        return v;
    }

    private LinearLayout column() {
        LinearLayout l = new LinearLayout(host);
        l.setOrientation(VERTICAL);
        l.setPadding(0, 0, 0, Theme.dpi(host, 16));
        return l;
    }

    private ScrollView scroller(View child) {
        ScrollView s = new ScrollView(host);
        s.setFillViewport(true);
        s.addView(child, new ScrollView.LayoutParams(LayoutParams.MATCH_PARENT, LayoutParams.WRAP_CONTENT));
        return s;
    }

    private static void detach(View v) {
        if (v.getParent() instanceof ViewGroup) ((ViewGroup) v.getParent()).removeView(v);
    }

    /** Re-flows the panes for the current window size class. */
    void onChromeRelayout() {
        boolean wide = MainActivity.isWide(host);
        int s4 = Theme.dpi(host, 16);
        removeAllViews();
        colA.removeAllViews();
        colB.removeAllViews();
        detach(collector.view); detach(testsBlock); detach(statusCard); detach(footer);
        LayoutParams foot = new LayoutParams(LayoutParams.MATCH_PARENT, LayoutParams.WRAP_CONTENT);
        LayoutParams card = new LayoutParams(LayoutParams.MATCH_PARENT, LayoutParams.WRAP_CONTENT);
        card.leftMargin = card.rightMargin = s4;
        card.topMargin = Theme.dpi(host, 8);
        card.bottomMargin = Theme.dpi(host, 8);
        if (wide) {
            setOrientation(HORIZONTAL);
            colA.addView(testsBlock);
            colB.addView(statusCard, card);
            colB.addView(collector.view);
            rightPane.addView(footer, foot);
            addView(leftPane, new LayoutParams(0, LayoutParams.MATCH_PARENT, 1));
            View rule = new View(host);
            rule.setBackgroundColor(Theme.outlineVariant);
            addView(rule, new LayoutParams(Math.max(1, Theme.dpi(host, 1)), LayoutParams.MATCH_PARENT));
            addView(rightPane, new LayoutParams(0, LayoutParams.MATCH_PARENT, 1));
        } else {
            setOrientation(VERTICAL);
            colA.addView(statusCard, card);
            colA.addView(testsBlock);
            colA.addView(collector.view);
            leftPane.addView(footer, foot);
            addView(leftPane, new LayoutParams(LayoutParams.MATCH_PARENT, LayoutParams.MATCH_PARENT));
        }
    }

    /**
     * A launch that isn't a runner's: its options preselect what a run by hand takes. The launcher is
     * exported, so any app can send these extras; only a device-runner build (build-apk.sh with
     * DEVICE_RUNNER=1) takes a collector from them. A runner's launch carries its own (`Launch`).
     */
    void applyIntent(Intent it) {
        // As the preset buttons, nothing changes while a run is going: its collector was fixed at Start.
        if (it == null || running || isRunnerLaunch(it)) return;
        // A host that isn't a non-blank string, or a port out of range, leaves the collector as it is.
        String newHost = Collector.RUNNER ? it.getStringExtra("host") : null;
        if (newHost != null) newHost = newHost.trim();
        int newPort = it.getIntExtra("port", Collector.PORT);
        if (newHost != null && !newHost.isEmpty() && newPort > 0 && newPort <= 65535)
            useCollector(newHost, newPort);
        String preset = it.getStringExtra("preset");
        if ("full".equals(preset)) { fullPreset = true; presetChanged(); }
        else if ("quick".equals(preset)) { fullPreset = false; presetChanged(); }
    }

    private static final String KEY_HOST = "rindbench.collector_host", KEY_PORT = "rindbench.collector_port",
            KEY_COLLECTOR_SET = "rindbench.collector_set", KEY_LIBS = "rindbench.libraries",
            KEY_SECS = "rindbench.sections", KEY_FULL = "rindbench.full", KEY_EXACT = "rindbench.picker_exact";
    /** The activity's onSaveInstanceState. */
    void saveState(Bundle out) {
        // Saved always: the collector as it is (runnerHost and runnerPort, default included) is what a restored
        // view sends to, even in a new process, whichever intent it comes back with.
        out.putBoolean(KEY_COLLECTOR_SET, true);
        // The picker as it is (or, before the list loads, what its first load will preselect), and the preset.
        // A shown picker's switches exactly, so a list the person turned all off stays off; a list that never
        // showed (it failed to load) saves what it would have preselected.
        boolean shown = loadedOnce && catalogReady;
        out.putString(KEY_LIBS, shown ? String.join(",", checked(libSw)) : pickLibs);
        out.putString(KEY_SECS, shown ? String.join(",", checked(secSw)) : pickSecs);
        out.putBoolean(KEY_EXACT + ".libraries", shown || exactLibs);
        out.putBoolean(KEY_EXACT + ".sections", shown || exactSecs);
        out.putBoolean(KEY_FULL, fullPreset);
        out.putString(KEY_HOST, runnerHost);
        out.putInt(KEY_PORT, runnerPort);
    }

    /**
     * Sends runs to {@code h}:{@code p}, or with a null {@code h} to the USB or built-in collector, and probes
     * it if it changed; an unchanged one keeps the collector the last probe found.
     */
    private boolean useCollector(String h, int p) {
        boolean changed = h == null ? runnerHost != null : !h.equals(runnerHost) || p != runnerPort;
        if (!changed) return false;
        cancelManualStart();
        runnerHost = h;
        runnerPort = h == null ? Collector.PORT : p;
        runCollector = null;
        // After setup, probe the new target; a probe of the old one still out is then ignored.
        if (changed && screenProbesOn) findCollector();
        return changed;
    }

    /** What a status title says about the run: green for ready, running and done; error red for a failure; plain otherwise. */
    private enum Status { OK, NEUTRAL, ERROR }

    /** The one place the status title changes, so its colour always matches what it says. */
    private void setStatus(String text, Status kind) {
        statusTitle.setText(text);
        statusTitle.setTextColor(kind == Status.ERROR ? Theme.error
                : kind == Status.NEUTRAL ? Theme.onSurface : Theme.primary);
    }

    private void setBody(String s) {
        statusLbl.setText(s);
        statusLbl.setVisibility(s == null || s.isEmpty() ? GONE : VISIBLE);
    }

    private void presetChanged() {
        boolean full = fullPreset;
        Theme.selectSegment(quickBtn, !full, !running);
        Theme.selectSegment(fullBtn, full, !running);
        quickBtn.setContentDescription("Quick test" + (!full ? ", selected" : ""));
        fullBtn.setContentDescription("Full test" + (full ? ", selected" : ""));
        timingHint.setText(full ? "3 rounds, 10 × 100 ms, 300 ms warm-up" : "1 round, 5 × 50 ms, 150 ms warm-up");
    }

    private void countsChanged() {
        int lon = 0, gon = 0, mon = 0, mall = 0, gall = 0;
        for (CompoundButton s : libSw.values()) if (s.isChecked()) lon++;
        for (Map.Entry<String, CompoundButton> e : secSw.entrySet()) {
            if (e.getKey().startsWith("More: ")) { mall++; if (e.getValue().isChecked()) mon++; }
            else { gall++; if (e.getValue().isChecked()) gon++; }
        }
        String libs = libSw.isEmpty() ? "" : lon == libSw.size() ? "All " + lon + " selected" : lon + " of " + libSw.size() + " selected";
        String groups = gall == 0 ? "" : gon + " of " + gall + " selected" + (mon > 0 ? ", plus " + mon + " more" : "");
        libsRow.setSupporting(libs);
        groupsRow.setSupporting(groups);
        libsRow.view.setContentDescription("Libraries" + (libs.isEmpty() ? "" : ", " + libs));
        groupsRow.view.setContentDescription("Operations" + (groups.isEmpty() ? "" : ", " + groups));
        agreeChanged();
    }

    private static final String CATALOG_FAILURE = "the list of tests couldn't be read";

    private void catalogFailed() {
        catalog = null;
        catalogReady = false;
        loadedOnce = true;
        detailsText = "Could not load test list.";
        setStatus("Could not load tests", Status.ERROR);
        agreeChanged();
        dropLaunch(CATALOG_FAILURE);
    }

    private void loaded(String cat) {
        try {
            catalog = new JSONObject(cat);
            if (catalog.has("error")) {
                String failure = catalog.optString("error");
                catalogFailed();
                setBody(failure);
                return;
            }
            JSONObject d = catalog.getJSONObject("device");
            String sha = catalog.optString("rind_commit");
            if (sha.length() > 12) sha = sha.substring(0, 12);
            JSONArray rows = catalog.getJSONArray("rows"), libs = catalog.getJSONArray("libraries"), secs = catalog.getJSONArray("sections");
            detailsText = String.format(Locale.US,
                    "Device: %s\nChip: %s\nSystem: %s\nrind commit: %s\nTests: %d rows across %d libraries\nOpenSSL: %s",
                    d.optString("product"), d.optString("cpu"), d.optString("os"),
                    sha, rows.length(), libs.length(),
                    catalog.optBoolean("openssl") ? "Built in" : "Not in this build");
            Map<String, Integer> lc = new LinkedHashMap<>(), sc = new LinkedHashMap<>();
            for (int i = 0; i < rows.length(); i++) {
                JSONObject r = rows.getJSONObject(i);
                String lib = r.optString("library"), sec = r.optString("section");
                lc.put(lib, lc.getOrDefault(lib, 0) + 1);
                sc.put(sec, sc.getOrDefault(sec, 0) + 1);
            }
            java.util.Set<String> wantLibs = csv(pickLibs);
            java.util.Set<String> wantSecs = csv(pickSecs);
            for (int i = 0; i < libs.length(); i++) {
                String l = libs.getString(i);
                boolean on = exactLibs ? wantLibs.contains(l) : wantLibs.isEmpty() || wantLibs.contains(l);
                libRows.add(checkRow(l, lc.getOrDefault(l, 0), on, true, libSw, l));
            }
            for (int i = 0; i < secs.length(); i++) {
                String s = secs.getString(i);
                int n = sc.getOrDefault(s, 0);
                boolean on = n > 0 && (exactSecs ? wantSecs.contains(s)
                        : wantSecs.isEmpty() ? !s.startsWith("More: ") : wantSecs.contains(s));
                View row = checkRow(s.startsWith("More: ") ? s.substring(6) : s, n, on, n > 0, secSw, s);
                if (s.startsWith("More: ")) moreRows.add(row); else groupRows.add(row);
            }
            catalogReady = true;
            if (!running && resultsText.isEmpty()) {
                setStatus("Ready", Status.OK);
                setBody("");
            }
        } catch (Exception e) {
            catalogFailed();
            return;
        }
        countsChanged();
        agreeChanged();
        JSONObject st = nativeStatus();
        loadedOnce = true;
        // The run lives in the native library, past this activity: after a recreation, such as a
        // dark mode switch, pick up a run that's going, or show the results of one that finished.
        if (st.optBoolean("running")) {
            localOnlyRun = "none".equals(st.optString("sink"));
            enterRunning();
            scheduleAutostart();
            return;
        }
        String run = st.optString("run_id", "");
        if (!run.isEmpty()) {
            if (!run.equals(clearedRun)) showFinished(st, false);
        } else {
            reportLayout("ready");
        }
        // A finished run's results stay up, but a fresh runner launch still starts its own run.
        scheduleAutostart();
    }

    /**
     * A launch that reaches the activity already open (onNewIntent). A runner's replaces any launch still
     * waiting, which gets its own outcome first; any other preselects as applyIntent does, and its
     * `libraries` and `sections` set the picker once the list is up (before then, the list's first load
     * takes the latest such launch's).
     */
    void newLaunch(Intent it) {
        if (it == null) return;
        if (isRunnerLaunch(it)) {
            dropLaunch("a later launch replaced it");
            // A run going turns it away now, changing nothing; before the list loads, the view doesn't know of
            // a run that outlived its activity yet, so the library is asked.
            if (running || nativeStatus().optBoolean("running")) {
                notStarted("a run is going");
                return;
            }
            // Its collector applies now, for the screen. The launch's own run probes the targets it arrived with.
            Launch l = new Launch(it, runnerHost, runnerPort);
            if (l.setsCollector) useCollector(l.host, l.port);
            showLaunch(l);
            pending = l;
            if (loadedOnce) scheduleAutostart();
            return;
        }
        applyIntent(it);
        if (!it.hasExtra("libraries") && !it.hasExtra("sections")) return;
        if (!loadedOnce) preselect(it);
        else if (!running) applySelection(it);
    }

    /**
     * Shows a runner launch on the picker and preset as it arrives, so a later intent that preselects can
     * still change them for runs by hand; the launch's own run keeps the launch as it was.
     */
    private void showLaunch(Launch l) {
        fullPreset = l.full;
        if (loadedOnce) {
            showSelection(l.libs, l.secs, true, true);
            presetChanged();
        } else {
            exactLibs = exactSecs = false;
            pickLibs = l.libs == null ? null : String.join(",", l.libs);
            pickSecs = l.secs == null ? null : String.join(",", l.secs);
        }
    }

    /** Keeps a launch's `libraries` and `sections` for the list's first load, each only if it gives it. */
    private void preselect(Intent it) {
        if (it == null) return;
        if (it.hasExtra("libraries")) { pickLibs = it.getStringExtra("libraries"); exactLibs = false; }
        if (it.hasExtra("sections")) { pickSecs = it.getStringExtra("sections"); exactSecs = false; }
    }

    /** A launch's `libraries` and `sections` extras, on the loaded list: it changes only what it names. */
    private void applySelection(Intent it) {
        boolean libs = it.hasExtra("libraries"), secs = it.hasExtra("sections");
        showSelection(libs ? new ArrayList<>(csv(it.getStringExtra("libraries"))) : null,
                secs ? new ArrayList<>(csv(it.getStringExtra("sections"))) : null, libs, secs);
    }

    /**
     * Sets the picker's switches: with {@code libs} (or {@code secs}) set, to the names it lists, or to the
     * defaults when it lists none (every library; every group with rows but the More ones).
     */
    private void showSelection(List<String> wantLibs, List<String> wantSecs, boolean libs, boolean secs) {
        if (libs)
            for (Map.Entry<String, CompoundButton> e : libSw.entrySet())
                e.getValue().setChecked(wantLibs == null || wantLibs.isEmpty() || wantLibs.contains(e.getKey()));
        if (secs)
            for (Map.Entry<String, CompoundButton> e : secSw.entrySet()) {
                String s = e.getKey();
                e.getValue().setChecked(e.getValue().isEnabled() && (wantSecs == null || wantSecs.isEmpty()
                        ? !s.startsWith("More: ") : wantSecs.contains(s)));
            }
        if (libs || secs) countsChanged();
    }

    /**
     * Queues the pending launch's run, 3 s later, so a runner can capture the picker first (README). A
     * launch that brings the app back reaches onNewIntent before onStart, so while the app is off screen
     * it waits for onStart; onStop drops it. It is dropped, not kept for later, when a run is already going
     * or the Bench tab isn't shown. Its run takes the launch as it arrived; the picker and preset show it.
     */
    private void scheduleAutostart() {
        if (pending == null || autostart != null || !onScreen || !loadedOnce) return;
        if (!catalogReady) {
            dropLaunch(CATALOG_FAILURE);
            return;
        }
        if (running) {
            dropLaunch("a run is going");
            return;
        }
        if (!tabShown) {
            dropLaunch("the Bench tab isn't shown");
            return;
        }
        final Launch l = pending;
        final List<String> libs = l.libs != null && !l.libs.isEmpty() ? l.libs : defaultLibraries();
        final List<String> secs = l.secs != null && !l.secs.isEmpty() ? l.secs : defaultSections();
        // Its own collector, probed now on its own: nothing that arrives later, nor another probe, decides
        // where its run sends results.
        final QueuedRun run = new QueuedRun(l, libs, secs);
        autostart = run;
        requestLaunchProbe(run, l.targets());
        ui.postDelayed(run, 3000);
        ui.postDelayed(run.probeDeadline, PROBE_DEADLINE_MS);
    }

    /**
     * Asks the one launch-probe worker for {@code targets}. A later request closes the socket and
     * cancels DNS, then the same worker probes the new targets. It does not join a canceled probe.
     */
    private void requestLaunchProbe(QueuedRun run, List<String[]> targets) {
        synchronized (launchProbeLock) {
            launchProbeTicket++;
            cancelLaunchIo();
            launchProbeTargets = targets;
            launchProbeRun = run;
            launchManualTicket = 0;
            if (launchProbeWorker == null) {
                launchProbeStop = false;
                launchProbeWorker = new Thread(this::launchProbeLoop, "launch-probe");
                launchProbeWorker.start();
            } else {
                launchProbeLock.notifyAll();
            }
        }
    }

    /** Cancel a queued manual Start when consent or collector settings change. */
    private void cancelManualStart() {
        synchronized (launchProbeLock) {
            if (launchManualTicket == 0) return;
        }
        clearLaunchProbe();
    }

    /** A Start tap's own probe of the targets captured at the tap. The screen worker is not consulted. */
    private static final long PROBE_DEADLINE_MS = 6000;
    private Runnable launchManualDeadline;

    private void requestManualProbe(List<String> libs, List<String> secs, boolean full, List<String[]> targets) {
        synchronized (launchProbeLock) {
            launchProbeTicket++;
            cancelLaunchIo();
            launchProbeTargets = targets;
            launchProbeRun = null;
            launchManualTicket = launchProbeTicket;
            int ticket = launchManualTicket;
            launchManualDeadline = () -> finishManualProbe(ticket, libs, secs, full, LOCAL_COLLECTOR);
            ui.postDelayed(launchManualDeadline, PROBE_DEADLINE_MS);
            launchManualLibs = libs;
            launchManualSecs = secs;
            launchManualFull = full;
            if (launchProbeWorker == null) {
                launchProbeStop = false;
                launchProbeWorker = new Thread(this::launchProbeLoop, "launch-probe");
                launchProbeWorker.start();
            } else {
                launchProbeLock.notifyAll();
            }
        }
    }

    private void finishManualProbe(int ticket, List<String> libs, List<String> secs, boolean full,
                                   CollectorResult collector) {
        if (disposed) return;
        synchronized (launchProbeLock) {
            if (ticket != launchManualTicket || ticket != launchProbeTicket) return;
        }
        start(libs, secs, full, collector);
    }

    private void launchProbeLoop() {
        while (true) {
            final List<String[]> targets;
            final QueuedRun run;
            final int ticket;
            final int manualTicket;
            final List<String> libs;
            final List<String> secs;
            final boolean full;
            synchronized (launchProbeLock) {
                while (launchProbeTargets == null && !launchProbeStop) {
                    try {
                        launchProbeLock.wait();
                    } catch (InterruptedException e) {
                        return;
                    }
                }
                if (launchProbeStop && launchProbeTargets == null) return;
                targets = launchProbeTargets;
                run = launchProbeRun;
                ticket = launchProbeTicket;
                manualTicket = launchManualTicket;
                libs = launchManualLibs;
                secs = launchManualSecs;
                full = launchManualFull;
                launchProbeTargets = null;
                launchProbeRun = null;
            }
            CollectorResult answer = probeCollector(targets, true, ticket);
            if (answer == null) continue;
            ui.post(() -> {
                if (disposed) return;
                synchronized (launchProbeLock) {
                    if (ticket != launchProbeTicket) return;
                }
                if (run != null) {
                    if (autostart == run) run.probed(answer);
                } else if (manualTicket == ticket) {
                    finishManualProbe(ticket, libs, secs, full, answer);
                }
            });
        }
    }

    /** The pending launch starts after 3 s and its probe answer, or saves results locally after the deadline. */
    private final class QueuedRun implements Runnable {
        private final Launch l;
        private final List<String> libs, secs;
        /** The probe's collector, or an empty host and zero port when the probe times out. */
        private CollectorResult target;
        private boolean due;
        // DNS resolution and any stale worker request must not leave this launch queued indefinitely.
        private final Runnable probeDeadline = this::probeTimedOut;

        QueuedRun(Launch l, List<String> libs, List<String> secs) {
            this.l = l;
            this.libs = libs;
            this.secs = secs;
        }

        private void probeTimedOut() {
            if (autostart == this) {
                clearLaunchProbe();
                probed(LOCAL_COLLECTOR);
            }
        }

        void probed(CollectorResult t) {
            ui.removeCallbacks(probeDeadline);
            target = t;
            if (due && autostart == this) run();
        }

        @Override public void run() {
            if (autostart != this) return;
            due = true;
            // Until its probe answers, its collector isn't known: wait for it, still queued.
            if (target == null) return;
            autostart = null;
            pending = null;
            if (!onScreen || !tabShown || running) {
                notStarted(running ? "a run is going" : "the app or the Bench tab was left");
                return;
            }
            // A finished run's results stay until the library accepts this start, whose fresh status then
            // replaces them; a launch dropped or refused leaves them shown and restorable.
            agree.setChecked(true);
            start(libs, secs, l.full, target);
        }
    }

    /** A start that didn't happen, for a device runner: RINDBENCH_RUN {"started":false,"reason":...}. */
    private static void notStarted(String reason) {
        try {
            android.util.Log.w("RindBench", "RINDBENCH_RUN " + new JSONObject().put("started", false).put("reason", reason));
        } catch (Exception ignored) {}
    }

    private void cancelAutostart() {
        if (autostart != null) {
            ui.removeCallbacks(autostart);
            ui.removeCallbacks(autostart.probeDeadline);
            autostart = null;
        }
        clearLaunchProbe();
    }

    private void clearLaunchProbe() {
        if (launchManualDeadline != null) {
            ui.removeCallbacks(launchManualDeadline);
            launchManualDeadline = null;
        }
        boolean wasManual;
        synchronized (launchProbeLock) {
            wasManual = launchManualTicket != 0;
            launchProbeTargets = null;
            launchProbeRun = null;
            launchManualTicket = 0;
            launchProbeTicket++;
            cancelLaunchIo();
        }
        if (wasManual) agreeChanged();
    }

    /**
     * One machine-readable line per screen state, for a device runner checking the screen without a person:
     *   RINDBENCH_LAYOUT {"phase":"ready","w":411,"h":914,"wide":false,"folded":true,"fits":true,"clipped":[]}
     * w and h are dp. The library and group pickers open in sheets, so "folded" is true. "clipped" names the
     * run controls, the status summary and View results button, the results preview ("score"), and the app bar
     * ("title") when one is cut off or out of view; fits is false when any is.
     */
    private void reportLayout(String phase) {
        layoutPhase = phase;
        if (layoutQueued) return;
        layoutQueued = true;
        ui.postDelayed(this::sampleLayout, 600);
    }

    private void sampleLayout() {
        layoutQueued = false;
        if (!onScreen || !tabShown || !hasWindowFocus()) return;
        String phase = layoutPhase;
        if (phase == null) return;
        try {
            List<String> clipped = new ArrayList<>();
            if (!onView(footer) || !whole(footer)) clipped.add("run controls");
            if (!onView(statusHeader)) clipped.add("status");
            if (resultsTeaser.getVisibility() == VISIBLE && !onView(resultsTeaser)) clipped.add("score");
            View bar = host instanceof MainActivity ? ((MainActivity) host).appBar() : null;
            if (bar != null && (!onView(bar) || !whole(bar))) clipped.add("title");
            float d = getResources().getDisplayMetrics().density;
            View root = host.getWindow().getDecorView();
            JSONObject o = new JSONObject();
            o.put("phase", phase);
            o.put("w", Math.round(root.getWidth() / d));
            o.put("h", Math.round(root.getHeight() / d));
            o.put("wide", MainActivity.isWide(host));
            o.put("folded", true);
            o.put("fits", clipped.isEmpty());
            o.put("clipped", new JSONArray(clipped));
            android.util.Log.i("RindBench", "RINDBENCH_LAYOUT " + o);
        } catch (Exception e) {
            android.util.Log.w("RindBench", "RINDBENCH_LAYOUT failed: " + e);
        }
    }

    @Override
    public void onWindowFocusChanged(boolean hasFocus) {
        super.onWindowFocusChanged(hasFocus);
        if (hasFocus && onScreen && tabShown && layoutPhase != null) reportLayout(layoutPhase);
    }

    /** Whether all of v is on screen: shown, laid out, and not clipped by a scrolling pane or the window. */
    private static boolean onView(View v) {
        android.graphics.Rect r = new android.graphics.Rect();
        return v.isShown() && v.getWidth() > 0 && v.getGlobalVisibleRect(r)
                && r.width() >= v.getWidth() && r.height() >= v.getHeight();
    }

    /** Whether v got all the height it asks for at its width. Re-lays out afterwards, since measure() overwrites its size. */
    private static boolean whole(View v) {
        if (v.getWidth() == 0) return false;
        v.measure(MeasureSpec.makeMeasureSpec(v.getWidth(), MeasureSpec.EXACTLY),
                MeasureSpec.makeMeasureSpec(0, MeasureSpec.UNSPECIFIED));
        boolean ok = v.getMeasuredHeight() <= v.getHeight() + 1;
        v.requestLayout();
        return ok;
    }

    private static java.util.Set<String> csv(String s) {
        java.util.Set<String> out = new java.util.LinkedHashSet<>();
        if (s != null) for (String p : s.split(",")) if (!p.trim().isEmpty()) out.add(p.trim());
        return out;
    }

    /** Multi-select list item for the Libraries and Groups sheets. */
    private View checkRow(String title, int count, boolean on, boolean en, Map<String, CompoundButton> dict, String key) {
        LinearLayout row = new LinearLayout(host);
        row.setOrientation(HORIZONTAL);
        row.setGravity(Gravity.CENTER_VERTICAL);
        row.setMinimumHeight(Theme.dpi(host, 56));
        row.setPaddingRelative(Theme.dpi(host, 12), Theme.dpi(host, 4), Theme.dpi(host, 24), Theme.dpi(host, 4));
        CheckBox cb = Theme.checkBox(host);
        cb.setChecked(on);
        cb.setEnabled(en);
        cb.setOnCheckedChangeListener((v, c) -> countsChanged());
        dict.put(key, cb);
        TextView l = Theme.text(host, title, Theme.Type.BODY_LARGE, Theme.onSurface);
        TextView n = Theme.text(host, String.valueOf(count), Theme.Type.BODY_MEDIUM, Theme.onSurfaceVariant);
        LayoutParams lp = new LayoutParams(0, LayoutParams.WRAP_CONTENT, 1);
        lp.setMarginStart(Theme.dpi(host, 4));
        lp.setMarginEnd(Theme.dpi(host, 16));
        row.addView(cb);
        row.addView(l, lp);
        row.addView(n);
        String noun = count == 1 ? " test" : " tests";
        Theme.toggleRow(row, cb, title + ", " + count + noun, CheckBox.class);
        row.setEnabled(en);
        if (!en) { l.setAlpha(0.38f); n.setAlpha(0.38f); }
        return row;
    }

    private java.util.List<String[]> candidates() {
        java.util.List<String[]> c = new ArrayList<>();
        // A runner's collector, set by intent, is the only candidate: when it's down, results
        // save on the phone and go nowhere else, rather than to whichever collector answers.
        if (runnerHost != null && !runnerHost.isEmpty()) {
            c.add(new String[]{runnerHost, String.valueOf(runnerPort), "set by adb"});
            return c;
        }
        return defaultTargets();
    }

    /** One worker for the collector card. A replacement closes its socket and cancels its DNS. */
    private final Object screenProbeLock = new Object();
    private Thread screenProbeWorker;
    private List<String[]> screenProbeTargets;
    private int screenProbeTicket;
    private boolean screenProbeStop;
    private boolean screenProbesOn;
    private CancellationSignal screenDns;

    /** One worker for launch and manual-start probes. It never reads the screen worker's result. */
    private final Object launchProbeLock = new Object();
    private Thread launchProbeWorker;
    private List<String[]> launchProbeTargets;
    private QueuedRun launchProbeRun;
    private int launchProbeTicket;
    private boolean launchProbeStop;
    private FileDescriptor launchSocket;
    private CancellationSignal launchDns;
    private int launchManualTicket;
    private List<String> launchManualLibs, launchManualSecs;
    private boolean launchManualFull;
    private boolean disposed;
    private final AtomicInteger dnsSlots = new AtomicInteger(2);
    private String layoutPhase;
    private boolean layoutQueued;

    private void findCollector() {
        screenProbesOn = true;
        final List<String[]> targets = candidates();
        synchronized (screenProbeLock) {
            screenProbeTicket++;
            cancelScreenIo();
            screenProbeTargets = targets;
            if (screenProbeWorker == null) {
                screenProbeStop = false;
                screenProbeWorker = new Thread(this::screenProbeLoop, "collector-probe");
                screenProbeWorker.start();
            } else {
                screenProbeLock.notifyAll();
            }
        }
    }

    private void screenProbeLoop() {
        while (true) {
            final List<String[]> targets;
            final int ticket;
            synchronized (screenProbeLock) {
                while (screenProbeTargets == null && !screenProbeStop) {
                    try {
                        screenProbeLock.wait();
                    } catch (InterruptedException e) {
                        return;
                    }
                }
                if (screenProbeStop && screenProbeTargets == null) return;
                targets = screenProbeTargets;
                ticket = screenProbeTicket;
                screenProbeTargets = null;
            }
            CollectorResult hit = probeCollector(targets, false, ticket);
            if (hit == null) continue;
            final String[] answer = hit == LOCAL_COLLECTOR ? null : hit.endpoint;
            ui.post(() -> {
                if (disposed) return;
                synchronized (screenProbeLock) {
                    if (ticket != screenProbeTicket) return;
                }
                applyCollector(answer);
            });
        }
    }

    private static final class CollectorResult {
        final String[] endpoint;
        final FileDescriptor socket;
        CollectorResult(String[] endpoint, FileDescriptor socket) {
            this.endpoint = endpoint;
            this.socket = socket;
        }
    }

    private static final CollectorResult LOCAL_COLLECTOR = new CollectorResult(new String[]{"", "0"}, null);

    /**
     * The card only resolves addresses. A run opens one connection and keeps it live until Start
     * takes it or cancellation closes it. A replaced ticket returns null.
     */
    private CollectorResult probeCollector(List<String[]> targets, boolean launch, int ticket) {
        for (String[] c : targets) {
            if (!ticketLive(launch, ticket)) return null;
            int port;
            try {
                port = Integer.parseInt(c[1]);
            } catch (Exception e) {
                continue;
            }
            if (port <= 0 || port > 65535) continue;
            InetAddress addr = literalAddress(c[0]);
            if (addr == null) {
                if (c[0] != null && c[0].indexOf(':') >= 0) continue;
                addr = resolveName(c[0], launch, ticket, 2000);
            }
            if (!ticketLive(launch, ticket)) return null;
            if (addr == null) continue;
            if (!launch) return new CollectorResult(c, null);
            FileDescriptor s;
            try {
                int family = addr instanceof Inet6Address ? OsConstants.AF_INET6 : OsConstants.AF_INET;
                s = Os.socket(family, OsConstants.SOCK_STREAM, 0);
            } catch (ErrnoException e) {
                continue;
            }
            if (!armLaunchSocket(ticket, s)) {
                closeSocket(s);
                return null;
            }
            boolean keep = false;
            try {
                if (!connect(s, addr, port, ticket)) continue;
                if (!ticketLive(launch, ticket)) return null;
                String address = addr.getHostAddress();
                if (addr instanceof Inet6Address && ((Inet6Address) addr).getScopeId() > 0) {
                    int zone = address.indexOf('%');
                    if (zone >= 0) address = address.substring(0, zone);
                    address += "%" + ((Inet6Address) addr).getScopeId();
                }
                CollectorResult result = new CollectorResult(new String[]{address, c[1]}, s);
                keep = true;
                return result;
            } catch (ErrnoException | SocketException ignored) {
            } finally {
                if (!keep) disarmLaunchSocket(s);
            }
        }
        return ticketLive(launch, ticket) ? LOCAL_COLLECTOR : null;
    }

    private boolean connect(FileDescriptor fd, InetAddress address, int port, int ticket)
            throws ErrnoException, SocketException {
        Os.fcntlInt(fd, OsConstants.F_SETFL, OsConstants.O_NONBLOCK);
        try {
            Os.connect(fd, address, port);
            return true;
        } catch (ErrnoException e) {
            if (e.errno != OsConstants.EINPROGRESS) throw e;
        }
        StructPollfd poll = new StructPollfd();
        poll.fd = fd;
        poll.events = (short) OsConstants.POLLOUT;
        long end = android.os.SystemClock.elapsedRealtime() + 2000;
        while (ticketLive(true, ticket)) {
            long left = end - android.os.SystemClock.elapsedRealtime();
            if (left <= 0) break;
            if (Os.poll(new StructPollfd[]{poll}, (int) Math.min(50, left)) == 0) continue;
            // getpeername rejects failed connects, including POLLERR/POLLHUP.
            Os.getpeername(fd);
            return true;
        }
        return false;
    }

    private static void closeSocket(FileDescriptor fd) {
        if (fd != null && fd.valid()) try { Os.close(fd); } catch (ErrnoException ignored) {}
    }

    private boolean ticketLive(boolean launch, int ticket) {
        if (launch) {
            synchronized (launchProbeLock) { return ticket == launchProbeTicket && !launchProbeStop; }
        }
        synchronized (screenProbeLock) { return ticket == screenProbeTicket && !screenProbeStop; }
    }

    private boolean armLaunchSocket(int ticket, FileDescriptor s) {
        synchronized (launchProbeLock) {
            if (ticket != launchProbeTicket) return false;
            launchSocket = s;
            return true;
        }
    }

    private void disarmLaunchSocket(FileDescriptor s) {
        synchronized (launchProbeLock) {
            if (launchSocket != s) return;  // cancellation already closed it
            launchSocket = null;
            closeSocket(s);
        }
    }

    private void cancelLaunchIo() {
        if (launchDns != null) launchDns.cancel();
        launchDns = null;
        FileDescriptor s = launchSocket;
        launchSocket = null;
        closeSocket(s);
    }

    private void cancelScreenIo() {
        if (screenDns != null) screenDns.cancel();
        screenDns = null;
    }

    private InetAddress resolveName(String host, boolean launch, int ticket, int budgetMs) {
        if (host == null || host.isEmpty()) return null;
        long end = android.os.SystemClock.elapsedRealtime() + budgetMs;
        String name = host.toLowerCase(Locale.ROOT);
        boolean localName = name.endsWith(".local") || name.endsWith(".local.");
        boolean directDns = Build.VERSION.SDK_INT >= 29;
        // Give fast unicast answers in private .local zones a brief head
        // start, then try mDNS without extending the existing deadline.
        AtomicReference<InetAddress> platform = new AtomicReference<>();
        AtomicReference<CountDownLatch> platformDone = new AtomicReference<>();
        Runnable tryPlatform = () -> platformDone.set(startPlatformLookup(host, end, platform));
        if (directDns && ticketLive(launch, ticket)) {
            InetAddress address = Dns29.query(host, signal -> {
                if (launch) {
                    synchronized (launchProbeLock) { launchDns = signal; }
                } else {
                    synchronized (screenProbeLock) { screenDns = signal; }
                }
            }, () -> ticketLive(launch, ticket), end, localName ? tryPlatform : null);
            if (address != null || !localName) return address;
        }
        CountDownLatch done = platformDone.get();
        if (done == null && ticketLive(launch, ticket) && android.os.SystemClock.elapsedRealtime() < end) {
            done = startPlatformLookup(host, end, platform);
        }
        if (done == null) return null;
        while (ticketLive(launch, ticket)) {
            long left = end - android.os.SystemClock.elapsedRealtime();
            if (left <= 0) break;
            try {
                if (done.await(Math.min(50, left), TimeUnit.MILLISECONDS)) break;
            } catch (InterruptedException e) {
                return null;
            }
        }
        return ticketLive(launch, ticket) ? platform.get() : null;
    }

    private CountDownLatch startPlatformLookup(String host, long end, AtomicReference<InetAddress> address) {
        while (true) {
            int n = dnsSlots.get();
            if (n <= 0) return null;
            if (dnsSlots.compareAndSet(n, n - 1)) break;
        }
        CountDownLatch done = new CountDownLatch(1);
        Thread t = new Thread(() -> {
            try {
                InetAddress found = InetAddress.getByName(host);
                if (android.os.SystemClock.elapsedRealtime() <= end) address.set(found);
            } catch (Exception ignored) {
            } finally {
                dnsSlots.incrementAndGet();
                done.countDown();
            }
        }, "probe-dns");
        t.setDaemon(true);
        t.start();
        return done;
    }

    /** Loaded only on API 29+, where {@code DnsResolver} exists. */
    private static final class Dns29 {
        interface Arm { void arm(CancellationSignal signal); }

        static InetAddress query(String host, Arm arm, java.util.function.BooleanSupplier live,
                                 long end, Runnable delayedFallback) {
            CancellationSignal signal = new CancellationSignal();
            arm.arm(signal);
            long fallbackAt = android.os.SystemClock.elapsedRealtime() + 75;
            AtomicReference<InetAddress> got = new AtomicReference<>();
            CountDownLatch done = new CountDownLatch(1);
            try {
                android.net.DnsResolver.getInstance().query(null, host, android.net.DnsResolver.FLAG_NO_RETRY,
                        command -> command.run(), signal, new android.net.DnsResolver.Callback<List<InetAddress>>() {
                            @Override public void onAnswer(List<InetAddress> answer, int rcode) {
                                if (answer != null && !answer.isEmpty()
                                        && android.os.SystemClock.elapsedRealtime() <= end) got.set(answer.get(0));
                                done.countDown();
                            }
                            @Override public void onError(android.net.DnsResolver.DnsException error) {
                                done.countDown();
                            }
                        });
            } catch (Exception e) {
                done.countDown();
            }
            while (live.getAsBoolean() && done.getCount() != 0) {
                long now = android.os.SystemClock.elapsedRealtime();
                long left = end - now;
                if (left <= 0) break;
                if (delayedFallback != null) {
                    long untilFallback = fallbackAt - now;
                    if (untilFallback <= 0) {
                        delayedFallback.run();
                        delayedFallback = null;
                    } else {
                        left = Math.min(left, untilFallback);
                    }
                }
                try {
                    if (done.await(Math.min(50, left), TimeUnit.MILLISECONDS)) break;
                } catch (InterruptedException e) {
                    signal.cancel();
                    return null;
                }
            }
            if (!live.getAsBoolean() || done.getCount() != 0) { signal.cancel(); return null; }
            return got.get();
        }
    }

    private void showCollector(String icon, int tint, String title, String sub, boolean retry) {
        collector.leading.setImageDrawable(Theme.icon(host, icon, tint));
        collector.headline.setText(title);
        collector.setSupporting(sub);
        retryBtn.setVisibility(retry ? VISIBLE : GONE);
        collector.view.setContentDescription(title + (sub.isEmpty() ? "" : ". " + sub));
    }

    private void applyCollector(String[] h) {
        if (h != null) {
            if (!localOnlyRun && !running) {
                showCollector("ic_cloud_done", Theme.onSurfaceVariant, "Collector configured",
                        "Checks the connection at Start", false);
            }
        } else {
            collectorOK = false;
            if (!localOnlyRun && !running) {
                showCollector("ic_cloud_off", Theme.onSurfaceVariant, "Collector not connected",
                        "Results save on this phone", true);
            }
        }
    }

    private void updateCollectorFromStatus(JSONObject status) {
        String peer = status.optString("collector_peer", "");
        String sink = status.optString("sink");
        if (!peer.isEmpty() && !"null".equals(peer)) runCollector = peer;
        else if ("none".equals(sink) || "unreachable".equals(sink)) runCollector = "";
        updateCollectorFromSink(sink);
    }

    private void updateCollectorFromSink(String sink) {
        if (sink == null || sink.isEmpty()) return;
        if ("none".equals(sink)) {
            localOnlyRun = true;
            showCollector("ic_cloud_off", Theme.onSurfaceVariant, "Local results only", "", false);
        } else if ("connected".equals(sink)) {
            collectorOK = true;
            showCollector(running ? "ic_cloud_upload" : "ic_cloud_done", Theme.primary,
                    running ? "Sending to collector" : "Collector stream finished",
                    "Results also save on this phone", false);
        } else if ("lost".equals(sink)) {
            collectorOK = false;
            showCollector("ic_cloud_off", Theme.onSurfaceVariant, "Collector upload interrupted",
                    running ? "Saving results on this phone" : "Check local results on this phone", false);
        } else if ("unreachable".equals(sink)) {
            collectorOK = false;
            showCollector("ic_cloud_off", Theme.onSurfaceVariant, "Collector not connected",
                    "Results save on this phone", true);
        }
    }

    private void agreeChanged() {
        boolean waiting;
        synchronized (launchProbeLock) { waiting = launchManualTicket != 0; }
        boolean on = agree.isChecked() && catalogReady && !running && !waiting;
        startBtn.setEnabled(on);
        startBtn.setText(waiting ? "Finding collector…" : "Start");
        if (waiting) startBtn.setContentDescription("Finding the collector");
        else if (!catalogReady) startBtn.setContentDescription(loadedOnce ? "Start, could not load tests" : "Start, loading tests");
        else if (!agree.isChecked()) startBtn.setContentDescription("Start, turn on Share timings and device info first");
        else startBtn.setContentDescription("Start");
    }

    private void setControlsEnabled(boolean en) {
        Theme.selectSegment(quickBtn, !fullPreset, en);
        Theme.selectSegment(fullBtn, fullPreset, en);
        libsRow.setEnabled(en);
        groupsRow.setEnabled(en);
    }

    private void setAgreeEnabled(boolean en) {
        agree.setEnabled(en);
        consentRow.setEnabled(en);
        shareBtn.setEnabled(true);
        shareBtn.setAlpha(1f);
    }

    private void startTapped() {
        dropLaunch("a start by hand took its place");
        requestManualProbe(checked(libSw), checked(secSw), fullPreset, candidates());
        agreeChanged();
    }

    /** Every library the catalog lists: a launch's default, as the picker's first load has it. */
    private List<String> defaultLibraries() {
        List<String> out = new ArrayList<>();
        JSONArray a = catalog == null ? null : catalog.optJSONArray("libraries");
        for (int i = 0; a != null && i < a.length(); i++) out.add(a.optString(i));
        return out;
    }

    /** Every group the catalog has rows for but the More ones: a launch's default, as the picker's first load has it. */
    private List<String> defaultSections() {
        java.util.Set<String> withRows = new java.util.HashSet<>();
        JSONArray rows = catalog == null ? null : catalog.optJSONArray("rows");
        for (int i = 0; rows != null && i < rows.length(); i++) {
            JSONObject r = rows.optJSONObject(i);
            if (r != null) withRows.add(r.optString("section"));
        }
        List<String> out = new ArrayList<>();
        JSONArray a = catalog == null ? null : catalog.optJSONArray("sections");
        for (int i = 0; a != null && i < a.length(); i++) {
            String sec = a.optString(i);
            if (withRows.contains(sec) && !sec.startsWith("More: ")) out.add(sec);
        }
        return out;
    }

    private static JSONArray array(JSONObject s, String key) {
        JSONArray a = s.optJSONArray(key);
        return a != null ? a : new JSONArray();
    }

    /** The names whose switches are on, in the picker's order. */
    private static List<String> checked(Map<String, CompoundButton> sw) {
        List<String> on = new ArrayList<>();
        for (Map.Entry<String, CompoundButton> e : sw.entrySet()) if (e.getValue().isChecked()) on.add(e.getKey());
        return on;
    }

    /** Starts the selection captured at the tap or launch. */
    private void start(List<String> libs, List<String> secs, boolean full, CollectorResult target) {
        if (running || !agree.isChecked() || !catalogReady || libs.isEmpty() || secs.isEmpty()) {
            dropLaunch("a start by hand took its place");
        }
        if (running) return;
        if (!agree.isChecked() || !catalogReady) {
            notStarted(!catalogReady ? "the list of tests hasn't loaded" : "consent isn't given");
            return;
        }
        if (libs.isEmpty() || secs.isEmpty()) {
            setStatus("Nothing picked", Status.NEUTRAL);
            setBody("Turn on at least one library and group.");
            // A runner launch whose names matched nothing ends here: say so, as a refused native start does.
            notStarted(libs.isEmpty() ? "no library is picked" : "no group is picked");
            return;
        }
        try {
            JSONObject cfg = new JSONObject();
            cfg.put("libraries", new JSONArray(libs));
            cfg.put("sections", new JSONArray(secs));
            cfg.put("rounds", full ? 3 : 1);
            cfg.put("samples", full ? 10 : 5);
            cfg.put("sample_ms", full ? 100 : 50);
            cfg.put("warm_ms", full ? 300 : 150);
            File out = host.getExternalFilesDir(null);
            if (out == null) out = host.getFilesDir();
            cfg.put("out_dir", out.getAbsolutePath());
            cfg.put("label", "android");
            String config = cfg.toString();
            int collectorFd = -1;
            if (target.socket != null) {
                try {
                    try (ParcelFileDescriptor owned = ParcelFileDescriptor.dup(target.socket)) {
                        collectorFd = owned.detachFd();
                    }
                } catch (java.io.IOException | java.io.UncheckedIOException e) {
                    android.util.Log.w("RindBench", "Collector handoff failed; saving locally", e);
                }
            }
            dropLaunch("a start by hand took its place");
            final String runHost = collectorFd < 0 ? "" : target.endpoint[0];
            final int runPort = collectorFd < 0 ? 0 : Integer.parseInt(target.endpoint[1]);
            if (Native.start(config, collectorFd) != 0) {
                String why = new JSONObject(Native.status()).optString("start_error");
                notStarted("the native start refused it: " + why);
                setStatus("Could not start", Status.ERROR);
                setBody(why);
                return;
            }
            localOnlyRun = runHost.isEmpty();
            runCollector = localOnlyRun ? "" : collectorAddress(runHost, runPort);
            // What the run takes, for a device runner checking a launch's selection without a person, from the
            // rows the library picked as it accepted the start:
            //   RINDBENCH_RUN {"started":true,"start":N,"preset":"quick","libraries":[...],"libraries_missing":[...],
            //                  "sections":[...],"sections_missing":[...],"host":...,"port":...}
            // The run is going from here: its line can't keep it from being shown and polled.
            try {
                JSONObject st = nativeStatus();
                JSONObject run = new JSONObject();
                run.put("started", true);
                run.put("start", st.optLong("acked_start", 0));
                run.put("preset", full ? "full" : "quick");
                run.put("libraries", array(st, "libraries_run"));
                run.put("libraries_missing", array(st, "libraries_missing"));
                run.put("sections", array(st, "sections_run"));
                run.put("sections_missing", array(st, "sections_missing"));
                run.put("host", runHost);
                run.put("port", runPort);
                android.util.Log.i("RindBench", "RINDBENCH_RUN " + run);
            } catch (Exception e) {
                android.util.Log.i("RindBench", "RINDBENCH_RUN {\"started\":true}");
            }
        } catch (Exception e) {
            // A start that threw before the library took it still gets its outcome.
            dropLaunch("a start by hand took its place");
            notStarted("could not start: " + e);
            setStatus("Could not start", Status.ERROR);
            setBody(String.valueOf(e));
            return;
        }
        Theme.haptic(startBtn, true);
        enterRunning();
    }

    /** Shows a run as going and polls it: one this view started, or one already going when it was made. */
    private void enterRunning() {
        host.getWindow().addFlags(WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON);
        startBtn.setVisibility(GONE);
        clearBtn.setVisibility(GONE);
        stopBtn.setVisibility(VISIBLE);
        stopBtn.setEnabled(true);
        setAgreeEnabled(false);
        running = true;
        setControlsEnabled(false);
        resultsTeaser.setVisibility(GONE);
        resultsBtn.setVisibility(GONE);
        progress.setMax(1);
        progress.setProgress(0);
        progress.setVisibility(VISIBLE);
        setStatus("Starting", Status.OK);
        setBody("Warming up…");
        if (localOnlyRun) updateCollectorFromSink("none");
        else findCollector();
        agreeChanged();
        ui.post(poll);
        reportLayout("run");
    }

    private void stopTapped() {
        Theme.haptic(stopBtn, false);
        Native.stop();
        stopBtn.setEnabled(false);
        setStatus("Stopping", Status.NEUTRAL);
        setBody("Stops after the current test.");
    }

    private void clearTapped() {
        clearResults(true);
    }

    /** Clears a finished run's results, as Clear does; {@code probe} also probes the collector again. */
    private void clearResults(boolean probe) {
        if (running) return;
        localOnlyRun = false;
        runCollector = null;
        JSONObject cleared = nativeStatus();
        clearedRun = cleared.optString("run_id", "");
        agree.setChecked(false);
        setAgreeEnabled(true);
        resultsTeaser.setText("");
        resultsTeaser.setVisibility(GONE);
        resultsText = "";
        resultsBtn.setVisibility(GONE);
        clearBtn.setVisibility(GONE);
        startBtn.setVisibility(VISIBLE);
        stopBtn.setVisibility(GONE);
        setControlsEnabled(true);
        progress.setProgress(0);
        progress.setVisibility(GONE);
        setStatus("Ready", Status.OK);
        setBody("");
        layoutPhase = "ready";
        agreeChanged();
        if (probe) findCollector();
    }

    private static JSONObject nativeStatus() {
        try {
            return new JSONObject(Native.status());
        } catch (Exception e) {
            return new JSONObject();
        }
    }

    /** The activity's onStart and onStop. */
    void setOnScreen(boolean on) {
        onScreen = on;
        if (!on) {
            dropLaunch("the app was left before the run started");
        } else {
            if (loadedOnce) scheduleAutostart();
            if (layoutPhase != null) reportLayout(layoutPhase);
        }
    }

    /** MainActivity's tab selection: leaving the Bench tab cancels a queued autostart. */
    void setTabShown(boolean shown) {
        tabShown = shown;
        if (!shown) {
            dropLaunch("the Bench tab was left before the run started");
        } else if (layoutPhase != null) {
            reportLayout(layoutPhase);
        }
    }

    /** Drops the launch still waiting, queued or not, logging its outcome; nothing when there is none. */
    private void dropLaunch(String reason) {
        boolean had = pending != null;
        pending = null;
        cancelAutostart();
        if (had) notStarted(reason);
    }

    /** Stops polling, for the activity's onDestroy: a recreated activity's new view picks the run up. */
    void dispose() {
        disposed = true;
        ui.removeCallbacksAndMessages(null);
        synchronized (launchProbeLock) {
            launchProbeStop = true;
            launchProbeTargets = null;
            launchManualTicket = 0;
            cancelLaunchIo();
            launchProbeLock.notifyAll();
        }
        synchronized (screenProbeLock) {
            screenProbeStop = true;
            screenProbeTargets = null;
            cancelScreenIo();
            screenProbeLock.notifyAll();
        }
    }

    private boolean isWarm() {
        if (android.os.Build.VERSION.SDK_INT < 29) return false;
        int t = ((android.os.PowerManager) host.getSystemService(Context.POWER_SERVICE)).getCurrentThermalStatus();
        return t >= android.os.PowerManager.THERMAL_STATUS_SEVERE;
    }

    private void poll() {
        if (!running) return;
        try {
            JSONObject s = new JSONObject(Native.status());
            boolean still = s.optBoolean("running");
            running = still;
            int done = s.optInt("done"), total = Math.max(1, s.optInt("total"));
            progress.setMax(total);
            progress.setProgress(still ? done : (done > 0 ? total : 0));
            progress.setContentDescription("Run progress, " + (still ? done : (done > 0 ? total : 0)) + " of " + total);
            updateCollectorFromStatus(s);
            if (still && !s.has("run_start")) {
                // Accepted, still reaching the collector: no counters yet, so it stays "Starting".
                setStatus("Starting", Status.OK);
            } else if (still) {
                setStatus("Running " + s.optInt("round") + " of " + s.optInt("rounds"), Status.OK);
                String cur = s.optString("current", "");
                String warm = isWarm() ? " (warm)" : "";
                setBody(done + " of " + total + (cur.isEmpty() ? "" : " · " + cur) + warm);
            } else {
                showFinished(s, true);
                return;
            }
            renderResults(s.optJSONObject("results"));
        } catch (Exception e) {
            setBody("Status error.");
        }
        ui.postDelayed(poll, 1000);
    }

    /** A finished run's state: as poll sees it end, or as a recreated view finds it. */
    private void showFinished(JSONObject s, boolean justEnded) {
        running = false;
        updateCollectorFromStatus(s);
        boolean stopped = s.optBoolean("stopped");
        if (justEnded) Theme.haptic(statusCard, !stopped);
        setStatus(stopped ? "Stopped" : "Done", stopped ? Status.NEUTRAL : Status.OK);
        int errs = s.optInt("errors");
        String errTxt = errs > 0 ? " (" + errs + " errors)" : "";
        setBody(String.format(Locale.US, "%d tests in %.0f s%s",
                s.optInt("done"), s.optDouble("elapsed_s", 0), errTxt));
        int total = Math.max(1, s.optInt("total"));
        progress.setMax(total);
        progress.setProgress(s.optInt("done") > 0 ? total : 0);
        progress.setVisibility(VISIBLE);
        try {
            renderResults(s.optJSONObject("results"));
        } catch (Exception e) {
            setBody("Status error.");
        }
        String localError = s.optString("local_error", "");
        if (!localError.isEmpty()) {
            setStatus("Could not save full results", Status.ERROR);
            setBody(localError);
        }
        // A run that failed, as one whose thread panicked, says so rather than Done.
        String err = s.optString("error", "");
        if (!err.isEmpty()) {
            setStatus("Run failed", Status.ERROR);
            setBody(err);
        }
        host.getWindow().clearFlags(WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON);
        startBtn.setVisibility(VISIBLE);
        stopBtn.setVisibility(GONE);
        clearBtn.setVisibility(VISIBLE);
        setAgreeEnabled(true);
        setControlsEnabled(true);
        agreeChanged();
        reportLayout("done");
    }

    private void renderResults(JSONObject res) throws Exception {
        if (res == null) return;
        Map<String, Map<String, Double>> byOp = new TreeMap<>();
        List<String> errs = new ArrayList<>();
        for (Iterator<String> it = res.keys(); it.hasNext(); ) {
            String id = it.next();
            JSONObject r = res.getJSONObject(id);
            if ("error".equals(r.optString("t"))) { errs.add("ERROR " + id + ": " + r.optString("error")); continue; }
            String op = r.isNull("op") ? id : r.optString("op", id);
            String lib = r.isNull("library") ? "?" : r.optString("library", "?");
            byOp.computeIfAbsent(op, k -> new TreeMap<>()).put(lib, r.optDouble("ns"));
        }
        StringBuilder out = new StringBuilder();
        for (Map.Entry<String, Map<String, Double>> e : byOp.entrySet()) {
            Double rind = e.getValue().get("rind");
            out.append(e.getKey().replace("/{lib}", "")).append('\n');
            for (Map.Entry<String, Double> l : e.getValue().entrySet()) {
                out.append(String.format(Locale.US, "   %-16s %12s", l.getKey(), fmt(l.getValue())));
                if (rind != null && !"rind".equals(l.getKey()))
                    out.append(String.format(Locale.US, "   rind %.2fx", rind / l.getValue()));
                out.append('\n');
            }
        }
        for (String e : errs) out.append(e).append('\n');
        resultsText = out.toString();
        if (!byOp.isEmpty()) {
            StringBuilder tease = new StringBuilder();
            int show = Math.min(byOp.size(), 4), i = 0;
            for (Map.Entry<String, Map<String, Double>> e : byOp.entrySet()) {
                if (i++ >= show) break;
                Double rind = e.getValue().get("rind");
                tease.append(e.getKey().replace("/{lib}", "")).append("  ").append(rind == null ? "-" : fmt(rind)).append('\n');
            }
            if (byOp.size() > 4) tease.append("+").append(byOp.size() - 4).append(" more");
            resultsTeaser.setText(tease.toString().trim());
            resultsTeaser.setVisibility(VISIBLE);
            resultsBtn.setVisibility(VISIBLE);
        }
    }

    private static String fmt(double ns) {
        if (ns >= 1e6) return String.format(Locale.US, "%.3f ms", ns / 1e6);
        if (ns >= 1e3) return String.format(Locale.US, "%.3f µs", ns / 1e3);
        return String.format(Locale.US, "%.1f ns", ns);
    }

    private String copyKeys() throws java.io.IOException {
        java.nio.file.Path dst = host.getFilesDir().toPath().resolve("bench-tls-fixtures");
        // This private directory belongs to the catalog. A failed copy is never published,
        // and a subsequent load clears the partial files before trying again.
        if (java.nio.file.Files.exists(dst)) {
            try (java.util.stream.Stream<java.nio.file.Path> paths = java.nio.file.Files.walk(dst)) {
                for (java.nio.file.Path file : paths.sorted(java.util.Comparator.reverseOrder())
                        .toArray(java.nio.file.Path[]::new)) {
                    java.nio.file.Files.delete(file);
                }
            }
        }
        String[] dirs = host.getAssets().list("keys");
        if (dirs == null || dirs.length == 0) throw new java.io.IOException("Missing TLS fixture directories");
        for (String dir : dirs) {
            java.nio.file.Path d = java.nio.file.Files.createDirectories(dst.resolve(dir));
            String[] files = host.getAssets().list("keys/" + dir);
            if (files == null || files.length == 0) throw new java.io.IOException("Missing TLS fixtures in " + dir);
            for (String file : files) {
                try (java.io.InputStream in = host.getAssets().open("keys/" + dir + "/" + file)) {
                    java.nio.file.Files.copy(in, d.resolve(file));
                }
            }
        }
        return dst.toString();
    }

    private LinearLayout listSection(String title, List<View> rows, String empty) {
        LinearLayout s = new LinearLayout(host);
        s.setOrientation(VERTICAL);
        if (title != null) {
            TextView h = Theme.subheader(host, title);
            h.setPaddingRelative(Theme.dpi(host, 24), Theme.dpi(host, 16), Theme.dpi(host, 24), Theme.dpi(host, 4));
            s.addView(h);
        }
        if (rows.isEmpty()) s.addView(Sheet.body(host, empty, false));
        else for (View r : rows) { detach(r); s.addView(r); }
        return s;
    }

    private void openLibraries() { Sheet.show(host, "Libraries", listSection(null, libRows, "No libraries found.")); }

    private void openGroups() {
        LinearLayout s = new LinearLayout(host);
        s.setOrientation(VERTICAL);
        s.addView(listSection("Default groups", groupRows, "None."));
        s.addView(listSection("More groups, off by default", moreRows, "None."));
        Sheet.show(host, "Operations", s);
    }

    private void openShare() {
        Sheet.show(host, "What's shared", Sheet.body(host,
                "When you agree and tap Start, this app runs CPU tests that warm your phone.\n\n"
                + "It sends only timings plus your phone model, chip, system version, and CPU features to the collector. "
                + "It never sends your name, account, serial number, or location.\n\n"
                + "Results always save on this phone too, and you can tap Stop anytime.", false));
    }

    private static String collectorAddress(String host, int port) {
        return (host.contains(":") && !host.startsWith("[") ? "[" + host + "]" : host) + ":" + port;
    }

    void openDetails() {
        String col;
        if (runCollector != null) {
            col = runCollector.isEmpty() ? "This run saved locally" : "This run connected to " + runCollector;
        } else {
            List<String> configured = new ArrayList<>();
            for (String[] target : candidates()) {
                configured.add(collectorAddress(target[0], Integer.parseInt(target[1])) + " (" + target[2] + ")");
            }
            col = "Start tries " + String.join(", then ", configured);
        }
        LinearLayout panel = new LinearLayout(host);
        panel.setOrientation(VERTICAL);
        LinearLayout publisher = new LinearLayout(host);
        publisher.setGravity(Gravity.CENTER_VERTICAL);
        int inset = Theme.dpi(host, 8);
        ImageView mark = Theme.brandImage(host, "kixel_mark");
        LayoutParams logo = new LayoutParams(Theme.dpi(host, 30), Theme.dpi(host, 30));
        logo.setMarginEnd(inset);
        publisher.addView(mark, logo);
        publisher.addView(Theme.text(host, "kixel.ai", Theme.Type.TITLE_SMALL, Theme.onSurface));
        LayoutParams publisherSize = new LayoutParams(LayoutParams.MATCH_PARENT, LayoutParams.WRAP_CONTENT);
        publisherSize.setMarginStart(Theme.dpi(host, 24));
        publisherSize.bottomMargin = inset;
        panel.addView(publisher, publisherSize);
        panel.addView(Sheet.body(host, detailsText + "\nBenchmark suite: rind-bench\nCollector: " + col, true));
        Sheet.show(host, "Details", panel);
    }

    private void openResults() {
        // Results are a table: keep columns aligned and scroll sideways instead of wrapping.
        TextView tv = Sheet.body(host, resultsText.isEmpty() ? "No results yet." : resultsText, true);
        Theme.type(tv, Theme.Type.BODY_SMALL);
        tv.setTypeface(Typeface.MONOSPACE);
        tv.setHorizontallyScrolling(false);
        tv.setContentDescription("Results");
        android.widget.HorizontalScrollView h = new android.widget.HorizontalScrollView(host);
        h.addView(tv, new android.widget.HorizontalScrollView.LayoutParams(LayoutParams.WRAP_CONTENT, LayoutParams.WRAP_CONTENT));
        Sheet.show(host, "Results", h);
    }
}
