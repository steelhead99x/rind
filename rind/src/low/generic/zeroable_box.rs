// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// Apart from `zeroise`, whose other methods `proofs/` models rather than
// translates: Charon tells inherent methods apart by module, not by type.

use alloc::boxed::Box;
use core::mem::ManuallyDrop;

use super::zeroise::Zeroable;

/// A `Box<T>` that a wiped value may hold: all-bits-zero is `None`.
///
/// It is `Some` from construction until its holder's drop calls
/// [`Self::free`], which drops `T`, whose own drop wipes it, before the holder
/// wipes itself. `ManuallyDrop` leaves `free` the only code that drops it.
pub(crate) struct ZeroableBox<T>(ManuallyDrop<Option<Box<T>>>);

impl<T> ZeroableBox<T> {
    pub(crate) fn new(value: T) -> Self {
        Self(ManuallyDrop::new(Some(Box::new(value))))
    }

    #[expect(clippy::unreachable, reason = "freed only on drop")]
    pub(crate) fn get(&self) -> &T {
        // A `match` rather than `as_deref`, which Aeneas cannot translate.
        match &*self.0 {
            Some(value) => value,
            None => unreachable!("freed only on drop"),
        }
    }

    /// Drops and frees the value, if it has not yet.
    // A call of its own, which the drop proof names and every holder shares.
    #[inline(never)]
    pub(crate) fn free(&mut self) {
        // No call of `drop`, which Aeneas has no model of.
        let _ = self.0.take();
    }
}

impl<T> Drop for ZeroableBox<T> {
    fn drop(&mut self) {
        self.free();
    }
}

impl<T: Clone> Clone for ZeroableBox<T> {
    fn clone(&self) -> Self {
        Self::new(self.get().clone())
    }
}

// SAFETY: `Option<Box<T>>` is `None` at all-bits-zero, as the null pointer
// optimization guarantees.
unsafe impl<T> Zeroable for ZeroableBox<T> {}
