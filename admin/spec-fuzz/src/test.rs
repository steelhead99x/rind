use super::*;

#[test]
fn request_packs_bytes_but_keeps_decimal_fields() {
    assert_eq!(
        encode(&["shake128", "00ff", "16"]),
        b"\x1b\0\0\0\0\x08\0\0\0shake128\x01\x02\0\0\0\0\xff\0\x02\0\0\x0016"
    );
}

#[test]
fn decodes_consecutive_replies() {
    let mut replies = &b"\x06\0\0\0\0ff 01\x05\0\0\0\x01none"[..];
    assert_eq!(decode(&mut replies).unwrap(), "ff 01");
    assert_eq!(decode(&mut replies).unwrap(), "none");
    assert!(replies.is_empty());
}

#[test]
fn refuses_truncated_replies() {
    for mut reply in [&b"\x06\0\0"[..], &b"\x06\0\0\0\0ff"[..]] {
        assert_eq!(
            decode(&mut reply).unwrap_err().kind(),
            io::ErrorKind::UnexpectedEof
        );
    }
}

#[test]
fn refuses_bad_lengths_and_status() {
    for mut reply in [
        &b"\0\0\0\0"[..],
        &b"\x01\0\x02\0"[..],
        &b"\x05\0\0\0\x01abcd"[..],
        &b"\x04\0\0\0\x02bad"[..],
    ] {
        assert_eq!(
            decode(&mut reply).unwrap_err().kind(),
            io::ErrorKind::InvalidData
        );
    }
}

fn server_path() -> std::ffi::OsString {
    std::env::var_os("SPEC_FUZZ_SERVER").expect("set SPEC_FUZZ_SERVER")
}

/// The server's resident set, from procfs, where the host has one.
fn rss_kib(server: &Server) -> Option<u64> {
    let status = std::fs::read_to_string(format!("/proc/{}/status", server.child.id())).ok()?;
    let line = status.lines().find(|l| l.starts_with("VmRSS:"))?;
    line.split_whitespace().nth(1)?.parse().ok()
}

/// 100,000 sequential requests to one server, which must answer each
/// and keep its memory bounded, then exit cleanly at EOF.
#[test]
#[ignore = "requires the compiled Lean server"]
fn persistent_server() {
    let mut server = Server::start(Path::new(&server_path())).unwrap();
    let mut warm = None;
    for i in 0..100_000 {
        assert_eq!(
            server.ask(&["sha256", "616263ff"]),
            "8e3b08dc1236880bf0c55873db58b12d8bf0398b1b17c9686e015ccfe098d35d"
        );
        if i == 1_000 {
            warm = rss_kib(&server);
        }
    }
    if let (Some(warm), Some(last)) = (warm, rss_kib(&server)) {
        assert!(
            last <= warm + 32 * 1024,
            "spec-server grew from {warm} KiB to {last} KiB over 99,000 requests"
        );
    }
    server.finish().unwrap();
}

/// Every operation the fuzz target selects, through the real server, so
/// a field `encode` packs with the wrong kind fails here rather than
/// in the weekly run.
#[test]
#[ignore = "requires the compiled Lean server"]
fn every_operation() {
    spec_tests::init_fuzz();
    let mut server = Oracles::start();
    for selector in 0..spec_tests::FUZZ_OPERATIONS {
        let input: Vec<u8> = std::iter::once(selector)
            .chain((0..512u32).map(|i| (i * 31 + u32::from(selector)) as u8))
            .collect();
        spec_tests::fuzz_case(
            &input,
            Path::new("../../thirdparty/vectors"),
            &mut |words| server.ask(words),
        );
    }
    server.finish().unwrap();
}

fn field(kind: u8, data: &[u8]) -> Vec<u8> {
    let mut out = vec![kind];
    out.extend_from_slice(&(data.len() as u32).to_le_bytes());
    out.extend_from_slice(data);
    out
}

fn frame(body: &[u8]) -> Vec<u8> {
    [&(body.len() as u32).to_le_bytes()[..], body].concat()
}

/// Each malformed request gets one error frame (kind 2), then the server
/// exits non-zero.
#[test]
#[ignore = "requires the compiled Lean server"]
fn malformed_frames() {
    let name = field(0, b"sha256");
    let many: Vec<u8> = std::iter::once(name.clone())
        .chain((0..64).map(|_| field(1, b"\0")))
        .flatten()
        .collect();
    let cases: Vec<(&str, Vec<u8>)> = vec![
        ("truncated header", vec![5, 0]),
        ("zero length", frame(&[])),
        (
            "over 128 KiB",
            ((MAX_FRAME + 1) as u32).to_le_bytes().to_vec(),
        ),
        (
            "truncated payload",
            [&10u32.to_le_bytes()[..], b"\0\x01"].concat(),
        ),
        ("65 fields", frame(&many)),
        (
            "unknown kind",
            frame(&[name.clone(), field(3, b"ab")].concat()),
        ),
        ("raw spec name", frame(&field(1, b"sha256"))),
        (
            "long text field",
            frame(&[name, field(0, &[b'a'; 129])].concat()),
        ),
    ];
    for (label, request) in cases {
        expect_error(&server_path(), label, &request);
    }
}

#[test]
#[ignore = "requires the compiled model server"]
fn invalid_gcm_key_is_a_protocol_error() {
    let path = std::env::var_os("SPEC_FUZZ_MODELS").unwrap();
    let request = encode(&[
        "gcm-kernels",
        &"ab".repeat(15),
        &"cd".repeat(12),
        "-",
        "-",
        "-",
    ]);
    expect_error(&path, "invalid GCM key", &request);
}

fn expect_error(path: &std::ffi::OsStr, label: &str, request: &[u8]) {
    let mut child = Command::new(path)
        .arg("--binary")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut input = child.stdin.take().unwrap();
    // The server may stop reading once it has answered.
    let _ = input.write_all(request);
    drop(input);
    let mut output = Vec::new();
    child
        .stdout
        .take()
        .unwrap()
        .read_to_end(&mut output)
        .unwrap();
    let status = child.wait().unwrap();
    assert!(!status.success(), "{label}: exited {status}");
    assert!(output.len() > 5, "{label}: replied {output:?}");
    let len = u32::from_le_bytes(output[..4].try_into().unwrap()) as usize;
    assert_eq!(output.len(), 4 + len, "{label}: replied {output:?}");
    assert_eq!(output[4], 2, "{label}: replied {output:?}");
}
