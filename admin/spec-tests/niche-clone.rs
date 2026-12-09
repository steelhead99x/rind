//! The private niche type is exposed only to unstable rustc tests.
#![feature(temporary_niche_types)]

use core::num::niche_types::NonZeroU32Inner;
use std::io::{self, Write};

fn main() -> io::Result<()> {
    let mut out = io::stdout().lock();
    for line in io::stdin().lines() {
        let value = line?.parse().expect("nonzero u32 input");
        let inner = NonZeroU32Inner::new(value).expect("value is nonzero");
        let copied = Clone::clone(&inner);
        writeln!(out, "{}", copied.as_inner())?;
        out.flush()?;
    }
    Ok(())
}
