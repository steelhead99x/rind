package ai.kixel.rindbench;

import android.app.Activity;
import android.content.Intent;
import android.content.pm.PackageManager;
import android.os.Handler;
import android.os.Looper;
import android.view.Gravity;
import android.view.inputmethod.EditorInfo;
import android.widget.Button;
import android.widget.EditText;
import android.widget.FrameLayout;
import android.widget.LinearLayout;
import android.widget.ScrollView;
import android.widget.Switch;
import android.widget.TextView;

/** Contender is off until turned on and agreed. No network before that. Same list and card styling as Bench. */
final class ContenderView extends LinearLayout {
    static final int REQ_CAMERA = 71;
    static final int REQ_SCAN = 72;

    private final Handler ui = new Handler(Looper.getMainLooper());
    private final Activity host;
    private final ContenderClient client;
    private Switch enable, agree;
    private TextView statusTitle, statusBody;
    private LinearLayout statusCard, joinCard, battleCard;
    private Theme.Row enableRow, agreeRow;
    private android.widget.ImageView statusIcon;
    private EditText codeField;
    private TextView battleName, battleState;
    private Button openBattleBtn;
    private ContenderClient.Battle currentBattle;
    private boolean enabledOn;

    ContenderView(Activity host) {
        super(host);
        this.host = host;
        setOrientation(VERTICAL);
        setBackgroundColor(Theme.surface);
        setContentDescription("Contender page");
        client = new ContenderClient(ContenderClient.DEFAULT_BASE);
        int s2 = Theme.dpi(host, 8), s4 = Theme.dpi(host, 16);

        ScrollView scroll = new ScrollView(host);
        FrameLayout centre = new FrameLayout(host);
        LinearLayout root = Theme.readable(host, 720);
        root.setPadding(0, s2, 0, Theme.dpi(host, 24));

        TextView lead = Theme.text(host, "Find a live RindBench battle by code or QR. Nothing connects until both switches are on.",
                Theme.Type.BODY_MEDIUM, Theme.onSurfaceVariant);
        lead.setPadding(s4, s2, s4, s2);
        root.addView(lead);

        enable = Theme.switchM3(host, "Turn on Contender");
        enable.setOnCheckedChangeListener((v, on) -> enableChanged());
        enableRow = Theme.row(host, "Turn on Contender", null, null, enable);
        Theme.toggleRow(enableRow.view, enable, "Turn on Contender", Switch.class);
        root.addView(enableRow.view);

        agree = Theme.switchM3(host, "I agree to look up a battle");
        agree.setOnCheckedChangeListener((v, on) -> agreeChanged());
        agreeRow = Theme.row(host, "I agree to look up a battle", "The lookup sends the battle code to moq-bench.dev.", null, agree);
        Theme.toggleRow(agreeRow.view, agree, "I agree to look up a battle. No benchmark results are sent from this tab.", Switch.class);
        root.addView(agreeRow.view);
        agree.setEnabled(false);
        agreeRow.setEnabled(false);

        statusCard = Theme.card(host);
        LinearLayout sRow = new LinearLayout(host);
        sRow.setOrientation(HORIZONTAL);
        statusIcon = Theme.iconView(host, "ic_power", Theme.onSurfaceVariant);
        LinearLayout.LayoutParams il = new LinearLayout.LayoutParams(Theme.dpi(host, 24), Theme.dpi(host, 24));
        il.setMarginEnd(s4);
        sRow.addView(statusIcon, il);
        LinearLayout sCol = new LinearLayout(host);
        sCol.setOrientation(VERTICAL);
        statusTitle = Theme.text(host, "Contender is off", Theme.Type.TITLE_MEDIUM, Theme.onSurface);
        statusTitle.setAccessibilityLiveRegion(ACCESSIBILITY_LIVE_REGION_POLITE);
        statusBody = Theme.text(host, "Nothing connects while this is off.", Theme.Type.BODY_MEDIUM, Theme.onSurfaceVariant);
        sCol.addView(statusTitle);
        LinearLayout.LayoutParams bl = new LinearLayout.LayoutParams(LayoutParams.MATCH_PARENT, LayoutParams.WRAP_CONTENT);
        bl.topMargin = Theme.dpi(host, 4);
        sCol.addView(statusBody, bl);
        sRow.addView(sCol, new LinearLayout.LayoutParams(0, LayoutParams.WRAP_CONTENT, 1));
        statusCard.addView(sRow);
        root.addView(statusCard, cardLp());

        TextView joinHead = Theme.heading(host, "Find a battle", Theme.Type.TITLE_MEDIUM, Theme.onSurface);
        TextView hint = Theme.text(host, "Type the six-character battle code or scan its QR code.", Theme.Type.BODY_MEDIUM, Theme.onSurfaceVariant);
        codeField = new EditText(host);
        codeField.setHint("Battle code");
        codeField.setContentDescription("Battle code");
        Theme.type(codeField, Theme.Type.BODY_LARGE);
        codeField.setTextColor(Theme.onSurface);
        codeField.setHintTextColor(Theme.onSurfaceVariant);
        codeField.setBackground(fieldBg());
        codeField.setPadding(s4, s4, s4, s4);
        codeField.setMinHeight(Theme.dpi(host, 56));
        codeField.setSingleLine(true);
        codeField.setInputType(android.text.InputType.TYPE_CLASS_TEXT | android.text.InputType.TYPE_TEXT_FLAG_NO_SUGGESTIONS);
        codeField.setImeOptions(EditorInfo.IME_ACTION_GO);
        codeField.setOnEditorActionListener((v, a, e) -> { joinTapped(); return true; });

        Button scanBtn = Theme.button(host, "Scan QR code", Theme.Btn.OUTLINED, "ic_camera");
        scanBtn.setOnClickListener(v -> scanTapped());
        Button joinBtn = Theme.button(host, "Find", Theme.Btn.FILLED, null);
        joinBtn.setContentDescription("Find battle");
        joinBtn.setOnClickListener(v -> joinTapped());
        LinearLayout joinBtns = new LinearLayout(host);
        joinBtns.setOrientation(HORIZONTAL);
        joinBtns.setGravity(Gravity.END);
        joinBtns.addView(scanBtn);
        LinearLayout.LayoutParams jl = new LinearLayout.LayoutParams(LayoutParams.WRAP_CONTENT, LayoutParams.WRAP_CONTENT);
        jl.setMarginStart(s2);
        joinBtns.addView(joinBtn, jl);

        joinCard = new LinearLayout(host);
        joinCard.setOrientation(VERTICAL);
        joinCard.setPadding(s4, Theme.dpi(host, 24), s4, 0);
        joinCard.addView(joinHead);
        LinearLayout.LayoutParams hl = new LinearLayout.LayoutParams(LayoutParams.MATCH_PARENT, LayoutParams.WRAP_CONTENT);
        hl.topMargin = Theme.dpi(host, 4);
        hl.bottomMargin = s4;
        joinCard.addView(hint, hl);
        joinCard.addView(codeField);
        LinearLayout.LayoutParams btl = new LinearLayout.LayoutParams(LayoutParams.MATCH_PARENT, LayoutParams.WRAP_CONTENT);
        btl.topMargin = s2;
        joinCard.addView(joinBtns, btl);
        joinCard.setVisibility(GONE);
        root.addView(joinCard);

        battleName = Theme.heading(host, "", Theme.Type.TITLE_LARGE, Theme.onSurface);
        battleState = Theme.text(host, "", Theme.Type.BODY_MEDIUM, Theme.onSurfaceVariant);
        openBattleBtn = Theme.button(host, "Open in browser", Theme.Btn.FILLED, null);
        openBattleBtn.setOnClickListener(v -> openBattle());
        Button leaveBtn = Theme.button(host, "Back", Theme.Btn.OUTLINED, null);
        leaveBtn.setContentDescription("Back to battle code");
        leaveBtn.setOnClickListener(v -> leaveTapped());
        battleCard = Theme.card(host);
        battleCard.addView(battleName);
        LinearLayout.LayoutParams pl = new LinearLayout.LayoutParams(LayoutParams.MATCH_PARENT, LayoutParams.WRAP_CONTENT);
        pl.topMargin = Theme.dpi(host, 4);
        battleCard.addView(battleState, pl);
        LinearLayout actions = new LinearLayout(host);
        actions.setOrientation(HORIZONTAL);
        actions.setGravity(Gravity.END);
        actions.addView(leaveBtn);
        LinearLayout.LayoutParams open = new LinearLayout.LayoutParams(LayoutParams.WRAP_CONTENT, LayoutParams.WRAP_CONTENT);
        open.setMarginStart(s2);
        actions.addView(openBattleBtn, open);
        LinearLayout.LayoutParams buttons = new LinearLayout.LayoutParams(LayoutParams.MATCH_PARENT, LayoutParams.WRAP_CONTENT);
        buttons.topMargin = s2;
        battleCard.addView(actions, buttons);
        battleCard.setVisibility(GONE);
        root.addView(battleCard, cardLp());

        TextView foot = Theme.text(host, "Battles use moq-bench.dev. Joining and watching happen in your browser.",
                Theme.Type.BODY_SMALL, Theme.onSurfaceVariant);
        foot.setPadding(s4, Theme.dpi(host, 24), s4, 0);
        root.addView(foot);

        centre.addView(root, new FrameLayout.LayoutParams(LayoutParams.MATCH_PARENT, LayoutParams.WRAP_CONTENT,
                Gravity.CENTER_HORIZONTAL));
        scroll.addView(centre, new ScrollView.LayoutParams(LayoutParams.MATCH_PARENT, LayoutParams.WRAP_CONTENT));
        addView(scroll, new LayoutParams(LayoutParams.MATCH_PARENT, LayoutParams.MATCH_PARENT));
        refreshGate();
    }

    private LinearLayout.LayoutParams cardLp() {
        LinearLayout.LayoutParams lp = new LinearLayout.LayoutParams(LayoutParams.MATCH_PARENT, LayoutParams.WRAP_CONTENT);
        lp.leftMargin = lp.rightMargin = Theme.dpi(host, 16);
        lp.topMargin = Theme.dpi(host, 16);
        return lp;
    }

    /** M3 outlined text field container: 1dp outline, 2dp primary when focused. */
    private android.graphics.drawable.Drawable fieldBg() {
        android.graphics.drawable.StateListDrawable s = new android.graphics.drawable.StateListDrawable();
        android.graphics.drawable.GradientDrawable f = Theme.shape(android.graphics.Color.TRANSPARENT, Theme.dp(host, 4));
        f.setStroke(Theme.dpi(host, 2), Theme.primary);
        android.graphics.drawable.GradientDrawable n = Theme.shape(android.graphics.Color.TRANSPARENT, Theme.dp(host, 4));
        n.setStroke(Math.max(1, Theme.dpi(host, 1)), Theme.outline);
        s.addState(new int[]{android.R.attr.state_focused}, f);
        s.addState(new int[]{}, n);
        return s;
    }

    private void enableChanged() {
        if (!enable.isChecked()) {
            agree.setChecked(false);
            leaveTapped();
        }
        refreshGate();
        if (enable.isChecked() && agree.isChecked()) probe();
    }

    private void agreeChanged() {
        refreshGate();
        if (enable.isChecked() && agree.isChecked()) probe();
    }

    private void refreshGate() {
        agree.setEnabled(enable.isChecked());
        agreeRow.setEnabled(enable.isChecked());
        enabledOn = enable.isChecked() && agree.isChecked();
        // Turning Contender or I agree off drops any probe or lookup still out.
        if (!enabledOn) {
            probeSeq++;
            lookupSeq++;
            lookingUp = false;
            battleCard.setVisibility(GONE);
            currentBattle = null;
            battleName.setText("");
        }
        joinCard.setVisibility((enabledOn && battleCard.getVisibility() != VISIBLE) ? VISIBLE : GONE);
        if (!enable.isChecked()) {
            setStatus("Contender is off", OFF, "Nothing connects while this is off.");
            joinCard.setVisibility(GONE);
        } else if (!agree.isChecked()) {
            setStatus("Turn on I agree", ASK, "Nothing connects until you agree.");
            joinCard.setVisibility(GONE);
        }
    }

    private static final int OFF = 0, BUSY = 1, OK = 2, BAD = 3, ASK = 4;

    private void setStatus(String title, int kind, String body) {
        statusTitle.setText(title);
        statusTitle.setTextColor(kind == BAD ? Theme.error : Theme.onSurface);
        statusBody.setText(body);
        String icon = kind == OFF ? "ic_power" : kind == BUSY ? "ic_refresh" : kind == OK ? "ic_check_circle"
                : kind == BAD ? "ic_error" : "ic_info";
        int tint = kind == OK ? Theme.primary : kind == BAD ? Theme.error : Theme.onSurfaceVariant;
        statusIcon.setImageDrawable(Theme.icon(host, icon, tint));
    }

    private void probe() {
        setStatus("Checking moq-bench.dev…", BUSY, "Looking for the battle service.");
        final int seq = ++probeSeq;
        client.probeAvailability(ready -> ui.post(() -> {
            if (!enabledOn || seq != probeSeq) return;
            if (ready) setStatus("Battle site reachable", OK, "Enter a battle code to continue.");
            else setStatus("Battle service unavailable", BAD, "Could not verify moq-bench.dev.");
            joinCard.setVisibility(battleCard.getVisibility() == VISIBLE ? GONE : VISIBLE);
        }));
    }

    void scanTapped() {
        if (!enabledOn) return;
        if (host.checkSelfPermission(android.Manifest.permission.CAMERA) == PackageManager.PERMISSION_GRANTED) {
            openScanner();
        } else {
            host.requestPermissions(new String[]{android.Manifest.permission.CAMERA}, REQ_CAMERA);
        }
    }

    void onPermissionResult(int code, int[] grant) {
        if (code != REQ_CAMERA || !enabledOn) return;
        if (grant != null && grant.length > 0 && grant[0] == PackageManager.PERMISSION_GRANTED) openScanner();
        else cameraDenied();
    }

    void onScanResult(int result, Intent data) {
        if (!enabledOn || result != Activity.RESULT_OK || data == null) return;
        String code = data.getStringExtra(QrScannerActivity.EXTRA_CODE);
        if (code != null) {
            codeField.setText(code);
            joinTapped();
        }
    }

    private void openScanner() {
        host.startActivityForResult(new Intent(host, QrScannerActivity.class), REQ_SCAN);
    }

    private void cameraDenied() {
        setStatus("Camera is off", ASK,
                "Type the session code instead, or allow the camera in Settings.");
    }

    /** Count health probes and session lookups: a lookup supersedes a probe and earlier lookups, and Leave
     *  supersedes lookups, so only the latest answer is shown. */
    private int probeSeq, lookupSeq;
    /** A lookup is out and its "Looking up session…" status is showing. */
    private boolean lookingUp;

    private void joinTapped() {
        if (!enabledOn) return;
        String code = ContenderClient.codeFromQRString(codeField.getText() == null ? "" : codeField.getText().toString());
        probeSeq++;
        final int seq = ++lookupSeq;
        if (code == null) {
            lookingUp = false;
            setStatus("Enter a battle code", ASK, "Type the six-character code or scan the battle’s QR code.");
            return;
        }
        setStatus("Looking up battle…", BUSY, "Checking code " + code + ".");
        lookingUp = true;
        client.lookupBattle(code, (battle, error) -> ui.post(() -> {
            if (!enabledOn || seq != lookupSeq) return;
            lookingUp = false;
            if (battle == null) {
                setStatus(error != null ? error : "Could not find battle", BAD, "Check the code and try again.");
                currentBattle = null;
                battleCard.setVisibility(GONE);
                joinCard.setVisibility(VISIBLE);
                return;
            }
            currentBattle = battle;
            battleName.setText(battle.label);
            String description;
            switch (battle.phase) {
                case "lobby": description = "Waiting for players to get ready."; break;
                case "countdown": description = "The battle is about to start."; break;
                case "running": description = "The battle is running."; break;
                default: description = "The battle is complete."; break;
            }
            battleState.setText(description);
            openBattleBtn.setText("lobby".equals(battle.phase) ? "Join in browser" : "Watch in browser");
            battleCard.setVisibility(VISIBLE);
            joinCard.setVisibility(GONE);
            setStatus("Battle found", OK, "Code " + battle.code);
        }));
    }

    private void openBattle() {
        if (!enabledOn || currentBattle == null) return;
        try {
            host.startActivity(new Intent(Intent.ACTION_VIEW,
                    android.net.Uri.parse(ContenderClient.battleUrl(currentBattle))));
        } catch (android.content.ActivityNotFoundException e) {
            setStatus("No browser available", BAD, "Open moq-bench.dev in a browser on this device.");
        }
    }

    private void leaveTapped() {
        lookupSeq++; // a lookup still out can't bring the session back; a probe still finishes
        // A lookup cut off here showed "Looking up session…", which nothing else would replace.
        if (lookingUp) { lookingUp = false; if (enabledOn) probe(); }
        battleCard.setVisibility(GONE);
        currentBattle = null;
        battleName.setText("");
        if (enabledOn) joinCard.setVisibility(VISIBLE);
    }
}
