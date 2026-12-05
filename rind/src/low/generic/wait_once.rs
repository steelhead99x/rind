// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! A public value built on its first use and kept, which every use borrows.
//!
//! Outside the FIPS module, whose DRBG lock also waits, this is rind's one
//! wait. `ReuseCache` never waits, as a use that finds
//! the value missing does without it or builds its own copy. A use that must
//! return a borrow of the kept value, such as `rsa::PublicKey`'s
//! `AsRef<[u8]>` of its PKCS#1 encoding, can do neither, so a use that finds
//! another thread building the value spins until that thread publishes it.
//! The wait is one build of a public value, and nothing secret decides it.
//!
//! It is built only where the builder always runs again (`rind_lazy_der`,
//! set by build.rs): Unix and Windows threads. Targets without
//! compare-and-swap have no way to elect the one builder; on bare metal an
//! interrupt handler would wait on the code it interrupted, and under a
//! real-time OS a higher-priority task on a lower one; and the FIPS module
//! promises its child after `fork` no lock that only a missing thread would
//! release. Those build the value up front instead and do not compile this.
//! A hosted program that forks while another thread is building the value
//! and then uses it in the child waits forever, as with `std`'s `OnceLock`,
//! and a real-time thread spinning on a lower-priority builder pinned to the
//! same core waits until the scheduler runs that builder.

use core::cell::UnsafeCell;
use core::fmt;
use core::panic::{RefUnwindSafe, UnwindSafe};
use core::sync::atomic::{AtomicU8, Ordering};

use super::zeroise::Zeroable;

// Zero is a fresh cell, so a wiped one is too.
const EMPTY: u8 = 0;
const BUILDING: u8 = 1;
const READY: u8 = 2;

/// A value built by the first use that needs it, which later uses borrow.
///
/// A use that finds another thread building it waits until it is built.
pub(crate) struct WaitOnce<T> {
    state: AtomicU8,
    value: UnsafeCell<T>,
}

// SAFETY: `value` is written once, by the one thread that moves `state` from
// `EMPTY` to `BUILDING`, and read only once `state` is `READY`, which that
// thread stores with release ordering after writing it and readers load with
// acquire ordering.
unsafe impl<T: Send + Sync> Sync for WaitOnce<T> {}

// A panicking `build` returns `state` to `EMPTY` before `value` is written,
// so no use reads a value it left half-built.
impl<T: RefUnwindSafe + UnwindSafe> RefUnwindSafe for WaitOnce<T> {}

// A state of `EMPTY` beside any value, which no use reads before building it.
impl<T: Zeroable> Zeroable for WaitOnce<T> {}

/// Returns a cell to `EMPTY` if its build unwinds.
struct Unbuild<'a>(&'a AtomicU8);

impl Drop for Unbuild<'_> {
    fn drop(&mut self) {
        self.0.store(EMPTY, Ordering::Release);
    }
}

impl<T> WaitOnce<T> {
    /// An empty cell, holding `placeholder` until a use builds the value.
    pub(crate) const fn new(placeholder: T) -> Self {
        Self {
            state: AtomicU8::new(EMPTY),
            value: UnsafeCell::new(placeholder),
        }
    }

    /// The value, built with `build` if no use has built it yet; a use that
    /// finds another thread building it spins until that thread is done.
    pub(crate) fn get_or_build(&self, build: impl FnOnce() -> T) -> &T {
        // Once built, a use only loads: no exchange takes the cache line.
        if let Some(value) = self.get() {
            return value;
        }
        let mut build = Some(build);
        loop {
            match self.state.compare_exchange_weak(
                EMPTY,
                BUILDING,
                Ordering::Acquire,
                Ordering::Acquire,
            ) {
                Ok(_) => {
                    let unbuild = Unbuild(&self.state);
                    #[expect(
                        clippy::expect_used,
                        reason = "only the one exchange from EMPTY takes it, and a build \
                                  that unwinds leaves this call"
                    )]
                    let value = build.take().expect("built once")();
                    // SAFETY: winning the exchange makes this the only
                    // writer, and no reader reads before `READY`.
                    unsafe { *self.value.get() = value };
                    core::mem::forget(unbuild);
                    self.state.store(READY, Ordering::Release);
                }
                Err(READY) => {
                    // SAFETY: nothing writes `value` once `state` is
                    // `READY`, which this thread loaded with acquire ordering.
                    return unsafe { &*self.value.get() };
                }
                // Another thread is building it, or a weak exchange failed
                // spuriously.
                Err(_) => core::hint::spin_loop(),
            }
        }
    }

    fn get(&self) -> Option<&T> {
        match self.state.load(Ordering::Acquire) {
            // SAFETY: nothing writes `value` once `state` is `READY`.
            READY => Some(unsafe { &*self.value.get() }),
            _ => None,
        }
    }
}

impl<T: Clone + Default> Clone for WaitOnce<T> {
    /// A cell holding the value if it is built, and otherwise an empty one,
    /// which builds its own on first use: a builder may be writing this
    /// one's value, so it is not read.
    fn clone(&self) -> Self {
        match self.get() {
            Some(value) => Self {
                state: AtomicU8::new(READY),
                value: UnsafeCell::new(value.clone()),
            },
            None => Self::new(T::default()),
        }
    }
}

impl<T: fmt::Debug> fmt::Debug for WaitOnce<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("WaitOnce").field(&self.get()).finish()
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;

    #[test]
    fn builds_on_first_use() {
        let cell = WaitOnce::new(0u64);
        assert_eq!(format!("{cell:?}"), "WaitOnce(None)");
        assert_eq!(cell.clone().get_or_build(|| 9), &9);
        assert_eq!(cell.get_or_build(|| 7), &7);
        assert_eq!(cell.get_or_build(|| unreachable!()), &7);
        assert_eq!(cell.clone().get_or_build(|| unreachable!()), &7);
        assert_eq!(format!("{cell:?}"), "WaitOnce(Some(7))");
    }

    /// A build that panicked leaves the cell empty, so the next use builds
    /// it rather than waiting forever.
    #[test]
    // Catches the panic, which a `panic = "abort"` target such as wasm cannot.
    #[cfg(panic = "unwind")]
    fn rebuilds_after_a_panicked_build() {
        let cell = WaitOnce::new(0u64);
        let build = core::panic::AssertUnwindSafe(|| cell.get_or_build(|| panic!("build")));
        assert!(std::panic::catch_unwind(build).is_err());
        assert_eq!(cell.get_or_build(|| 7), &7);
    }

    /// Threads racing to build and read one cell all borrow the one value
    /// built once, and Miri finds no data race between the build and a read.
    #[test]
    // wasm32-wasip2 cannot spawn threads.
    #[cfg(not(target_family = "wasm"))]
    fn shared_across_threads() {
        use core::sync::atomic::AtomicUsize;
        let cell = WaitOnce::new([0u64; 4]);
        let builds = AtomicUsize::new(0);
        std::thread::scope(|s| {
            for _ in 0..4 {
                s.spawn(|| {
                    for _ in 0..3 {
                        let value = cell.get_or_build(|| {
                            builds.fetch_add(1, Ordering::Relaxed);
                            [7; 4]
                        });
                        assert_eq!(*value, [7; 4]);
                    }
                });
            }
        });
        assert_eq!(builds.load(Ordering::Relaxed), 1);
    }
}
