// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! [`ReuseCache`] for a target without 32-bit compare-and-swap, such as
//! `thumbv6m-none-eabi` or `riscv32imc-unknown-none-elf`.
//!
//! Such a target has no way to elect the one use that writes the value, as
//! an interrupt handler may use a key the code it interrupted is using, so
//! nothing is kept. A use there costs what the first use of a fresh cache
//! costs elsewhere, and returns the same, so no caller can tell the two
//! apart but by time.

use core::marker::PhantomData;

/// The kept value's place, which keeps none: every use builds its own or
/// does without.
#[derive(Clone, Debug)]
pub(crate) struct ReuseCache<T>(PhantomData<T>);

impl<T> ReuseCache<T> {
    pub(crate) fn new() -> Self {
        Self(PhantomData)
    }

    /// `None`, as every call is a first one.
    pub(crate) fn get_or_build(&self, _build: impl FnOnce() -> T) -> Option<&T> {
        None
    }

    /// The value, built with `build`.
    pub(crate) fn get_or_build_now(&self, build: impl FnOnce() -> T) -> T {
        build()
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;

    #[test]
    fn keeps_nothing() {
        let cache = ReuseCache::<u64>::new();
        assert_eq!(size_of_val(&cache), 0);
        for value in 0..3 {
            assert_eq!(cache.get_or_build(|| unreachable!()), None);
            assert_eq!(cache.get_or_build_now(|| value), value);
            assert_eq!(cache.clone().get_or_build(|| unreachable!()), None);
        }
    }
}
