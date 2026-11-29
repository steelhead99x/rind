package ai.kixel.rindbench;

import org.json.JSONObject;

import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.io.InputStream;
import java.net.HttpURLConnection;
import java.net.URL;
import java.nio.charset.StandardCharsets;
import java.util.Locale;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

/** Read-only client for the public RindBench Battle service. */
final class ContenderClient {
    static final String DEFAULT_BASE = "https://moq-bench.dev";
    private static final int MAX_RESPONSE_BYTES = 256 * 1024;

    private static final Pattern TYPED_CODE = Pattern.compile("[A-Za-z0-9]{6}");
    private static final Pattern CODE = Pattern.compile("[ABCDEFGHJKMNPQRSTUVWXYZ23456789]{6}");
    private static final Pattern BATTLE_PATH =
            Pattern.compile("/bench/battle/([A-Za-z0-9]{6})(?:/(?:join|play))?/?");

    final String baseURL;

    ContenderClient(String baseURL) {
        this.baseURL = baseURL == null || baseURL.isEmpty() ? DEFAULT_BASE : baseURL;
    }

    static final class Battle {
        final String code, label, phase;
        Battle(String code, String label, String phase) {
            this.code = code;
            this.label = label;
            this.phase = phase;
        }
    }

    interface BattleCallback { void done(Battle battle, String error); }

    static final class HttpResult {
        int code;
        byte[] raw;
        Exception err;
        boolean ok() { return code >= 200 && code < 300; }
        JSONObject json() {
            try {
                return raw == null ? null : new JSONObject(new String(raw, StandardCharsets.UTF_8));
            } catch (Exception e) { return null; }
        }
    }

    void get(String path, java.util.function.Consumer<HttpResult> done) {
        new Thread(() -> {
            HttpResult r = new HttpResult();
            HttpURLConnection c = null;
            try {
                URL url = new URL(baseURL + path);
                c = (HttpURLConnection) url.openConnection();
                c.setInstanceFollowRedirects(false);
                c.setConnectTimeout(8000);
                c.setReadTimeout(8000);
                c.setRequestMethod("GET");
                c.setRequestProperty("Accept", "application/json");
                c.setUseCaches(false);
                try { c.setRequestProperty("Cookie", ""); } catch (Exception ignored) {}
                r.code = c.getResponseCode();
                if (c.getContentLengthLong() > MAX_RESPONSE_BYTES)
                    throw new IOException("Contender response exceeds the size limit");
                try (InputStream in = r.code >= 400 ? c.getErrorStream() : c.getInputStream()) {
                    if (in != null) {
                        ByteArrayOutputStream out = new ByteArrayOutputStream();
                        byte[] buf = new byte[4096];
                        int n;
                        while ((n = in.read(buf)) != -1) {
                            if (n > MAX_RESPONSE_BYTES - out.size())
                                throw new IOException("Contender response exceeds the size limit");
                            out.write(buf, 0, n);
                        }
                        r.raw = out.toByteArray();
                    }
                }
            } catch (Exception e) {
                r.err = e;
            } finally {
                if (c != null) c.disconnect();
            }
            done.accept(r);
        }, "contender-http").start();
    }

    void probeAvailability(java.util.function.Consumer<Boolean> done) {
        get("/api/bench/config", result -> {
            JSONObject config = result.ok() ? result.json() : null;
            done.accept(result.err == null && config != null && config.has("turnstile_sitekey"));
        });
    }

    void lookupBattle(String code, BattleCallback done) {
        if (!CODE.matcher(code).matches()) {
            done.done(null, "Enter a six-character battle code.");
            return;
        }
        get("/api/bench/battle/" + code, result -> {
            JSONObject json = result.json();
            if (result.err != null) {
                done.done(null, "Could not reach moq-bench.dev.");
            } else if (result.code == 404 && json != null
                    && "no battle has this code".equals(json.optString("error"))) {
                done.done(null, "No battle matches that code.");
            } else if (!result.ok() || json == null || !code.equals(json.optString("code"))) {
                done.done(null, "Battle service unavailable.");
            } else {
                String phase = json.optString("phase");
                if (!"lobby".equals(phase) && !"countdown".equals(phase)
                        && !"running".equals(phase) && !"done".equals(phase)) {
                    done.done(null, "Battle service returned an unknown status.");
                    return;
                }
                String label = json.optString("label").trim();
                done.done(new Battle(code, label.isEmpty() ? "Battle " + code : label, phase), null);
            }
        });
    }

    static String codeFromQRString(String raw) {
        if (raw == null) return null;
        String text = raw.trim();
        if (text.length() > 256) return null;
        String code = text.toUpperCase(Locale.ROOT);
        if (TYPED_CODE.matcher(text).matches() && CODE.matcher(code).matches()) return code;
        try {
            URL url = new URL(text);
            String host = url.getHost().toLowerCase(Locale.ROOT);
            if (!"https".equals(url.getProtocol()) || url.getUserInfo() != null
                    || (url.getPort() != -1 && url.getPort() != 443)
                    || !("moq-bench.dev".equals(host) || "www.moq-bench.dev".equals(host))) return null;
            Matcher path = BATTLE_PATH.matcher(url.getPath());
            if (!path.matches()) return null;
            code = path.group(1).toUpperCase(Locale.ROOT);
            return CODE.matcher(code).matches() ? code : null;
        } catch (java.net.MalformedURLException e) {
            return null;
        }
    }

    static String battleUrl(Battle battle) {
        // The canonical battle page displays the current phase and offers Join while
        // the lobby is open, even if the app's lookup predates a phase change.
        return DEFAULT_BASE + "/bench/battle/" + battle.code + "/";
    }
}
