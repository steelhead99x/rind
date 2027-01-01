use super::*;

#[test]
fn section_limit_counts_whitespace_across_lines() {
    let pem = b"-----BEGIN PRIVATE KEY-----\nAA \nAA\n-----END PRIVATE KEY-----";
    let mut base64 = Vec::new();
    assert!(matches!(
        next_section(&mut &pem[..], &mut base64, 5),
        Ok(Some((Kind::Pkcs8, 3)))
    ));
    assert!(matches!(
        next_section(&mut &pem[..], &mut base64, 4),
        Err("section too large")
    ));
}

#[test]
fn section_capacity_is_bounded() {
    assert_eq!(section_capacity(0, 5), 3);
    assert_eq!(section_capacity(4, 5), 7);
    assert_eq!(section_capacity(usize::MAX, 5), 8);
    assert_eq!(section_capacity(usize::MAX, usize::MAX), usize::MAX);
}

/// Neither text outside sections nor a relabelled section makes the buffer
/// outgrow the room it was given.
#[test]
fn section_never_reallocates() {
    let relabelled = b"-----BEGIN PRIVATE KEY-----\nAAAA\n-----BEGIN UNKNOWN-----\nA\n";
    let mut pem = vec![b'A'; 100];
    pem.push(b'\n');
    for _ in 0..3 {
        pem.extend_from_slice(relabelled);
        pem.extend_from_slice(b"-----END UNKNOWN-----\n");
    }
    pem.extend_from_slice(b"-----BEGIN PRIVATE KEY-----\nAAAAA\n-----BEGIN PRIVATE KEY-----\nAA");
    pem.extend_from_slice(b"\n-----END PRIVATE KEY-----\n");
    let mut base64 = Vec::with_capacity(section_capacity(pem.len(), 7));
    let room = (base64.as_ptr(), base64.capacity());
    assert!(matches!(
        next_section(&mut &pem[..], &mut base64, 7),
        Ok(Some((Kind::Pkcs8, 5)))
    ));
    assert_eq!((base64.as_ptr(), base64.capacity()), room);
}
