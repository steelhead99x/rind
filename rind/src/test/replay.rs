// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Cases a test draws and checks natively, which Miri replays against rind.
//!
//! Miri interprets every statement, its oracle's and its harness's as well
//! as rind's, so a test that spends most of its time on those has them run
//! natively. `sh/miri.sh` first runs such tests natively with `RIND_REPLAY`
//! naming a directory, where each [`record`]s every case it drew with the
//! answer its oracle gave; under Miri the same test reads those [`cases`]
//! back and checks rind's answer on each against the recorded one. A case
//! holds only values, never anything the host's word size or byte order
//! shapes, so the host records for every target Miri runs.
//!
//! The cases are packed as raw words rather than text, which Miri would
//! spend minutes parsing.

use std::path::PathBuf;

/// The directory the cases live in.
const VAR: &str = "RIND_REPLAY";

/// `test`'s recording, named for the test, as `concat!(module_path!(),
/// "::name")` gives it.
fn path(test: &str) -> Option<PathBuf> {
    std::env::var_os(VAR).map(|dir| PathBuf::from(dir).join(test))
}

/// Appends `case` to `test`'s recording when `RIND_REPLAY` is set, starting
/// the file afresh at this process's first case. Miri records nothing.
pub(crate) fn record<T: Case>(test: &str, case: &T) {
    use std::collections::BTreeSet;
    use std::io::Write;
    use std::sync::Mutex;

    static STARTED: Mutex<BTreeSet<String>> = Mutex::new(BTreeSet::new());

    if cfg!(miri) {
        return;
    }
    let Some(path) = path(test) else {
        return;
    };
    let mut bytes = Vec::new();
    case.put(&mut bytes);
    let mut started = STARTED.lock().unwrap();
    let fresh = started.insert(test.to_owned());
    std::fs::OpenOptions::new()
        .create(true)
        .write(true)
        .truncate(fresh)
        .append(!fresh)
        .open(&path)
        .and_then(|mut file| file.write_all(&bytes))
        .unwrap_or_else(|e| panic!("recording {}: {e}", path.display()));
}

/// The cases `test` recorded natively: at least one, or it panics.
#[cfg(miri)]
pub(crate) fn cases<T: Case>(test: &str) -> Vec<T> {
    let path = path(test).unwrap_or_else(|| {
        panic!("{test} replays cases recorded natively in {VAR}, which is unset: run it through sh/miri.sh")
    });
    let bytes = std::fs::read(&path).unwrap_or_else(|e| panic!("reading {}: {e}", path.display()));
    let mut input = &bytes[..];
    let mut cases = Vec::new();
    while !input.is_empty() {
        cases.push(T::take(&mut input));
    }
    assert!(!cases.is_empty(), "{} holds no cases", path.display());
    cases
}

/// A value a case holds, packed as its bytes, little-endian.
pub(crate) trait Case: Sized {
    fn put(&self, out: &mut Vec<u8>);
    fn take(input: &mut &[u8]) -> Self;
}

macro_rules! int {
    ($($t:ty),*) => {$(
        impl Case for $t {
            fn put(&self, out: &mut Vec<u8>) {
                out.extend_from_slice(&self.to_le_bytes());
            }

            fn take(input: &mut &[u8]) -> Self {
                let (bytes, rest) = input
                    .split_first_chunk()
                    .expect("recording ends inside a value");
                *input = rest;
                <$t>::from_le_bytes(*bytes)
            }
        }
    )*};
}

int!(u8, i8, u64);

impl Case for bool {
    fn put(&self, out: &mut Vec<u8>) {
        u8::from(*self).put(out);
    }

    fn take(input: &mut &[u8]) -> Self {
        match u8::take(input) {
            0 => false,
            1 => true,
            other => panic!("recorded bool {other}"),
        }
    }
}

impl<T: Case> Case for Vec<T> {
    fn put(&self, out: &mut Vec<u8>) {
        (self.len() as u64).put(out);
        for x in self {
            x.put(out);
        }
    }

    fn take(input: &mut &[u8]) -> Self {
        let len = u64::take(input);
        (0..len).map(|_| T::take(input)).collect()
    }
}

impl<T: Case, const N: usize> Case for [T; N] {
    fn put(&self, out: &mut Vec<u8>) {
        for x in self {
            x.put(out);
        }
    }

    fn take(input: &mut &[u8]) -> Self {
        core::array::from_fn(|_| T::take(input))
    }
}

impl<T: Case> Case for Option<T> {
    fn put(&self, out: &mut Vec<u8>) {
        self.is_some().put(out);
        if let Some(x) = self {
            x.put(out);
        }
    }

    fn take(input: &mut &[u8]) -> Self {
        bool::take(input).then(|| T::take(input))
    }
}

macro_rules! tuple {
    ($($t:ident $i:tt),*) => {
        impl<$($t: Case),*> Case for ($($t,)*) {
            fn put(&self, out: &mut Vec<u8>) {
                $(self.$i.put(out);)*
            }

            fn take(input: &mut &[u8]) -> Self {
                ($($t::take(input),)*)
            }
        }
    };
}

tuple!(A 0, B 1, C 2);
tuple!(A 0, B 1, C 2, D 3);

#[test]
fn round_trips() {
    let case = (vec![0u64, u64::MAX], Some([1i8, -1]), None::<Vec<u8>>, true);
    let mut bytes = Vec::new();
    case.put(&mut bytes);
    case.put(&mut bytes);
    let mut input = &bytes[..];
    assert_eq!(
        <(Vec<u64>, Option<[i8; 2]>, Option<Vec<u8>>, bool)>::take(&mut input),
        case
    );
    assert_eq!(
        <(Vec<u64>, Option<[i8; 2]>, Option<Vec<u8>>, bool)>::take(&mut input),
        case
    );
    assert!(input.is_empty());
}
