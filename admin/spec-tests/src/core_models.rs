//! Differential checks for the executable standard-library models.
use std::cell::Cell;
use std::hint::black_box;
use std::mem::ManuallyDrop;
use std::num::NonZeroU32;
use std::ops::{BitAnd, DerefMut, Shr};

use crate::From::{Rind, Vector};
use crate::{Run, hex};

struct Case {
    a: Vec<u8>,
    b: Vec<u8>,
    x: u64,
    y: u64,
}

impl Case {
    fn result(&self) -> Result<u8, u8> {
        self.a.first().copied().ok_or(self.y as u8)
    }

    fn array<const N: usize>(&self) -> [u8; N] {
        std::array::from_fn(|i| self.b.get(i).copied().unwrap_or_default())
    }

    // Match a small set of const generic lengths, including the zero case.
    fn width(&self) -> usize {
        (self.x % 3) as usize
    }

    fn range(&self) -> bool {
        let start = self.x as u8;
        let end = self.y as u8;
        let item = self.a.first().copied().unwrap_or_default();
        let mut range = start..=end;
        if self.b.first().is_some_and(|b| b % 2 == 1) {
            for _ in range.by_ref() {}
        }
        range.contains(&item)
    }
}

fn number(n: impl std::fmt::Display) -> String {
    n.to_string()
}

fn flag(b: bool) -> String {
    (b as u8).to_string()
}

fn opt<T>(v: Option<T>, show: impl FnOnce(T) -> String) -> String {
    v.map_or_else(|| "none".to_owned(), show)
}

fn pair(a: String, b: String) -> String {
    format!("{a} {b}")
}

fn split((head, tail): (&u8, &[u8])) -> String {
    pair(number(head), hex(tail))
}

fn mutated(x: u8) -> u8 {
    x ^ 0xa5
}

fn mutate(xs: &mut [u8]) {
    xs.iter_mut().for_each(|x| *x = mutated(*x));
}

fn flat_chunks<const N: usize>(arrays: &[[u8; N]]) -> String {
    hex(arrays.as_flattened())
}

fn as_chunks<const N: usize>(i: &Case) -> String {
    let (chunks, rest) = i.a.as_chunks::<N>();
    pair(flat_chunks(chunks), hex(rest))
}

fn as_chunks_mut<const N: usize>(i: &Case) -> String {
    let mut a = i.a.clone();
    let (chunks, rest) = a.as_chunks_mut::<N>();
    let before = pair(flat_chunks(chunks), hex(rest));
    mutate(chunks.as_flattened_mut());
    mutate(rest);
    pair(before, hex(&a))
}

fn first_chunk<const N: usize>(i: &Case) -> String {
    opt(i.a.first_chunk::<N>(), |chunk| hex(chunk))
}

fn first_chunk_mut<const N: usize>(i: &Case) -> String {
    let mut a = i.a.clone();
    let chunk = a.first_chunk_mut::<N>();
    let before = opt(chunk.as_deref(), |c| hex(c));
    if let Some(c) = chunk {
        mutate(c);
    }
    pair(before, hex(&a))
}

fn last_chunk<const N: usize>(i: &Case) -> String {
    opt(i.a.last_chunk::<N>(), |chunk| hex(chunk))
}

fn split_first_chunk<const N: usize>(i: &Case) -> String {
    opt(i.a.split_first_chunk::<N>(), |(chunk, rest)| {
        pair(hex(chunk), hex(rest))
    })
}

fn width(i: &Case, by_width: [fn(&Case) -> String; 3]) -> String {
    by_width[i.width()](i)
}

fn chunks(mut iter: std::slice::Chunks<'_, u8>, len: usize) -> String {
    // Include next() calls after exhaustion, even for an empty slice.
    (0..len + 2)
        .map(|_| opt(iter.next(), hex))
        .collect::<Vec<_>>()
        .join(" ")
}

fn flatten(i: &Case, mutable: bool) -> String {
    // Use [[T; 2]] with empty, singleton and multi-array inputs.
    let mut rows = i.a.as_chunks::<2>().0.to_vec();
    if mutable {
        let slice = rows.as_flattened_mut();
        let before = hex(slice);
        mutate(slice);
        pair(before, flat_chunks(&rows))
    } else {
        hex(rows.as_flattened())
    }
}

fn array_map(i: &Case) -> String {
    let mut state = i.y as u8;
    hex(&i.array::<4>().map(|x| {
        let out = x.wrapping_add(state);
        state = state.wrapping_add(1);
        out
    }))
}

fn array_from_fn<const N: usize>(i: &Case) -> String {
    let mut state = i.y as u8;
    hex(&std::array::from_fn::<_, N, _>(|index| {
        let out = (index as u8).wrapping_add(state);
        state = state.wrapping_add(2);
        out
    }))
}

fn branch(i: &Case) -> String {
    // The real ? operator calls Try::branch. Record the value seen by the
    // continuation, so incorrect break and continue arms cannot agree.
    let mut seen = None;
    let mut use_qmark = || {
        let value = i.a.first().copied()?;
        seen = Some(value);
        Some(())
    };
    let _ = use_qmark();
    opt(seen, number)
}

#[expect(
    clippy::needless_question_mark,
    reason = "the question mark exercises the real FromResidual impl"
)]
fn residual() -> Option<u8> {
    // The None branch of ? calls FromResidual.
    Some(None::<u8>?)
}

struct Byte(u8);

impl Clone for Byte {
    fn clone(&self) -> Self {
        Self(self.0.wrapping_add(1))
    }
}

fn option_clone(i: &Case) -> String {
    let value = i.a.first().copied().map(Byte);
    opt(Clone::clone(&value), |b| number(b.0))
}

fn as_mut(i: &Case) -> String {
    let mut v = i.a.clone();
    let s = AsMut::<[u8]>::as_mut(&mut v);
    let before = hex(s);
    mutate(s);
    pair(before, hex(&v))
}

fn extend(i: &Case) -> String {
    let mut v = i.a.clone();
    Extend::<&u8>::extend(&mut v, &i.b);
    hex(&v)
}

fn drain<T>(mut next: impl FnMut() -> Option<T>, show: impl Fn(T) -> String, n: usize) -> String {
    // Include next() calls after exhaustion.
    (0..n)
        .map(|_| opt(next(), &show))
        .collect::<Vec<_>>()
        .join(" ")
}

// A stateful predicate that panics once its state reaches 255, so the
// models must propagate a panic from any call.
fn step(state: &mut u8, x: u8) -> u8 {
    assert_ne!(*state, u8::MAX);
    let out = x.wrapping_add(*state);
    *state += 1;
    out
}

fn chain(i: &Case) -> String {
    let mut it = i.a.iter().chain(&i.b);
    drain(|| it.next(), number, i.a.len() + i.b.len() + 2)
}

fn find_map(i: &Case) -> String {
    let mut state = i.y as u8;
    let mut it = i.a.iter();
    let found = it.find_map(|&x| {
        let out = step(&mut state, x);
        out.is_multiple_of(3).then_some(out)
    });
    pair(opt(found, number), hex(it.as_slice()))
}

fn all(i: &Case) -> String {
    let mut state = i.y as u8;
    let mut it = i.a.iter();
    let result = it.all(|&x| step(&mut state, x) < 200);
    pair(flag(result), hex(it.as_slice()))
}

fn any(i: &Case) -> String {
    let mut state = i.y as u8;
    let mut it = i.a.iter();
    let result = it.any(|&x| step(&mut state, x) >= 200);
    pair(flag(result), hex(it.as_slice()))
}

type Model = (&'static str, fn(&Case) -> String);

const MODELS: &[Model] = &[
    ("core.option.Option.and_then", |i| {
        opt(
            i.a.first().copied().and_then(|x| {
                let y = i.y as u8;
                assert_ne!(y, u8::MAX);
                x.checked_add(y)
            }),
            number,
        )
    }),
    ("core.result.Result.ok", |i| opt(i.result().ok(), number)),
    ("core.result.Result.is_err", |i| flag(i.result().is_err())),
    ("alloc.vec.Vec.try_reserve_exact", |i| {
        let mut v = i.a.clone();
        // Either a small allocation or guaranteed capacity overflow.
        let n = if i.x & 1 == 1 { usize::MAX } else { i.b.len() };
        pair(flag(v.try_reserve_exact(n).is_ok()), hex(&v))
    }),
    ("core.result.Result.map", |i| {
        match i.result().map(|x| x + i.y as u8) {
            Ok(x) => pair("1".into(), number(x)),
            Err(x) => pair("0".into(), number(x)),
        }
    }),
    ("core.slice.Slice.first", |i| opt(i.a.first(), number)),
    ("core.option.OptionShared0T.copied", |i| {
        opt(i.a.first().copied(), number)
    }),
    ("core.slice.Slice.split_first", |i| {
        opt(i.a.split_first(), split)
    }),
    ("core.slice.Slice.split_last", |i| {
        opt(i.a.split_last(), split)
    }),
    ("core.option.Option.as_deref", |i| {
        let value = (i.x & 1 == 1).then(|| i.a.clone());
        opt(value.as_deref(), hex)
    }),
    ("core.option.Option.as_deref_mut", |i| {
        let mut value = (i.x & 1 == 1).then(|| i.a.clone());
        let before = opt(value.as_deref_mut(), |view| {
            let before = hex(view);
            mutate(view);
            before
        });
        pair(before, opt(value.as_deref(), hex))
    }),
    ("Shared0Slice.Insts.CoreDefaultDefault.default", |_| {
        hex(<&[u8]>::default())
    }),
    ("core.option.Option.unwrap_or_default_shared", |i| {
        let value = (i.x & 1 == 1).then_some(i.a.as_slice());
        hex(value.unwrap_or_default())
    }),
    ("Mut0Slice.Insts.CoreDefaultDefault.default", |_| {
        hex(<&mut [u8]>::default())
    }),
    ("core.option.Option.unwrap_or_default", |i| {
        let mut value = (i.x & 1 == 1).then(|| i.a.clone());
        let view = value.as_deref_mut().unwrap_or_default();
        let before = hex(view);
        mutate(view);
        pair(before, opt(value.as_deref(), hex))
    }),
    (
        "core.option.Option.Insts.CoreOpsTry_traitTry.branch",
        branch,
    ),
    (
        "core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual",
        |_| opt(residual(), number),
    ),
    ("core.slice.Slice.first_chunk", |i| {
        width(i, [first_chunk::<0>, first_chunk::<1>, first_chunk::<2>])
    }),
    ("core.slice.Slice.first_chunk_mut", |i| {
        width(
            i,
            [
                first_chunk_mut::<0>,
                first_chunk_mut::<1>,
                first_chunk_mut::<2>,
            ],
        )
    }),
    ("core.slice.SliceArray.as_flattened_mut", |i| {
        flatten(i, true)
    }),
    ("core.slice.SliceArray.as_flattened", |i| flatten(i, false)),
    (
        "core.option.Option.Insts.CoreCloneClone.clone",
        option_clone,
    ),
    ("core.array.Array.map", array_map),
    ("core.num.Usize.div_ceil", |i| {
        number((i.x as usize).div_ceil(i.y as usize))
    }),
    ("core.num.U32.div_ceil", |i| {
        number((i.x as u32).div_ceil(i.y as u32))
    }),
    ("core.num.Usize.ilog2", |i| number((i.x as usize).ilog2())),
    ("core.bool.Bool.then_some", |i| {
        opt((i.x & 1 == 1).then_some(i.y as u8), number)
    }),
    ("Shared0Slice.Insts.CoreCmpPartialEqArray.eq", |i| {
        flag(PartialEq::<[u8; 2]>::eq(&i.a.as_slice(), &i.array::<2>()))
    }),
    ("core.num.I16.wrapping_neg", |i| {
        number((i.x as i16).wrapping_neg() as u16)
    }),
    ("core.num.I32.wrapping_neg", |i| {
        number((i.x as i32).wrapping_neg() as u32)
    }),
    ("core.num.U8.wrapping_neg", |i| {
        number((i.x as u8).wrapping_neg())
    }),
    ("core.num.U32.wrapping_neg", |i| {
        number((i.x as u32).wrapping_neg())
    }),
    ("core.num.U64.wrapping_neg", |i| number(i.x.wrapping_neg())),
    ("core.num.Usize.wrapping_neg", |i| {
        number((i.x as usize).wrapping_neg())
    }),
    ("core.num.I8.unsigned_abs", |i| {
        number((i.x as i8).unsigned_abs())
    }),
    ("core.slice.Slice.as_chunks", |i| {
        width(i, [as_chunks::<0>, as_chunks::<1>, as_chunks::<2>])
    }),
    ("core.slice.Slice.chunks", |i| {
        chunks(i.a.chunks(i.y as usize), i.a.len())
    }),
    (
        "core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next",
        |i| {
            // A Chunks value exists only for a nonzero size.
            chunks(i.a.chunks((i.y as usize).max(1)), i.a.len())
        },
    ),
    ("core.slice.Slice.as_chunks_mut", |i| {
        width(
            i,
            [as_chunks_mut::<0>, as_chunks_mut::<1>, as_chunks_mut::<2>],
        )
    }),
    ("core.hint.black_box", |i| number(black_box(i.x))),
    (
        "Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from",
        |i| opt(usize::try_from(i.x).ok(), number),
    ),
    ("core.slice.Slice.split_first_chunk", |i| {
        width(
            i,
            [
                split_first_chunk::<0>,
                split_first_chunk::<1>,
                split_first_chunk::<2>,
            ],
        )
    }),
    ("core.slice.raw.from_mut", |i| {
        let mut x = i.x as u8;
        let s = std::slice::from_mut(&mut x);
        let before = hex(s);
        mutate(s);
        pair(before, number(x))
    }),
    ("core.slice.Slice.last_chunk", |i| {
        width(i, [last_chunk::<0>, last_chunk::<1>, last_chunk::<2>])
    }),
    ("core.num.Usize.next_multiple_of", |i| {
        number((i.x as usize).next_multiple_of(i.y as usize))
    }),
    ("core.mem.manually_drop.ManuallyDrop.new", |i| {
        number(ManuallyDrop::into_inner(ManuallyDrop::new(i.x)))
    }),
    (
        "core.mem.manually_drop.ManuallyDrop.Insts.CoreOpsDerefDeref.deref",
        |i| number(*ManuallyDrop::new(i.x)),
    ),
    (
        "core.mem.manually_drop.ManuallyDrop.Insts.CoreOpsDerefDerefMut.deref_mut",
        |i| {
            let mut value = ManuallyDrop::new(i.x as u8);
            let view = DerefMut::deref_mut(&mut value);
            let before = *view;
            *view = mutated(*view);
            pair(number(before), number(ManuallyDrop::into_inner(value)))
        },
    ),
    ("BoxSlice.Insts.CoreConvertFromShared0Slice.from", |i| {
        hex(&Box::<[u8]>::from(i.a.as_slice()))
    }),
    ("core.slice.Slice.last", |i| opt(i.a.last(), number)),
    ("Shared0U64.Insts.CoreOpsBitShrUsizeU64.shr", |i| {
        number(<&u64>::shr(&i.x, i.y as usize))
    }),
    ("Shared0U8.Insts.CoreOpsBitShrI32U8.shr", |i| {
        number(<&u8>::shr(&(i.x as u8), i.y as i32))
    }),
    ("Shared0U8.Insts.CoreOpsBitBitAndU8U8.bitand", |i| {
        number(<&u8>::bitand(&(i.x as u8), i.y as u8))
    }),
    ("Shared0U64.Insts.CoreOpsBitBitAndU64U64.bitand", |i| {
        number(<&u64>::bitand(&i.x, i.y))
    }),
    ("alloc.vec.Vec.Insts.CoreConvertAsMutSlice.as_mut", as_mut),
    ("alloc.vec.Vec.Insts.CoreConvertAsMutSlice", as_mut),
    (
        "alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend",
        extend,
    ),
    (
        "alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT",
        extend,
    ),
    ("core.num.U64.ilog2", |i| number(i.x.ilog2())),
    ("core.ops.range.RangeInclusive.contains", |i| {
        flag(i.range())
    }),
    ("core.option.Option.Insts.CoreCmpPartialEqOption.eq", |i| {
        flag(i.a.first() == i.b.first())
    }),
    ("Mut1A.Insts.CoreCmpPartialEqMut0B.eq", |i| {
        flag(<&mut u64>::eq(&&mut { i.x }, &&mut { i.y }))
    }),
    ("core.array.from_fn", |i| {
        width(
            i,
            [array_from_fn::<0>, array_from_fn::<1>, array_from_fn::<2>],
        )
    }),
    ("core.num.U32.swap_bytes", |i| {
        number((i.x as u32).swap_bytes())
    }),
    ("core.num.U32.count_ones", |i| {
        number((i.x as u32).count_ones())
    }),
    ("core.num.nonzero.NonZero.get", |i| {
        number(NonZeroU32::new((i.x as u32).max(1)).unwrap().get())
    }),
    ("core.convert.FromU64Bool", |i| {
        number(u64::from(i.x & 1 == 1))
    }),
    ("core.convert.FromU8Bool", |i| {
        number(u8::from(i.x & 1 == 1))
    }),
    ("I32.Insts.CoreConvertFromU8.from", |i| {
        number(i32::from(i.y as u8))
    }),
    ("I64.Insts.CoreConvertFromU32.from", |i| {
        number(i64::from(i.y as u32))
    }),
    (
        "U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from",
        |i| opt(u8::try_from(i.y as usize).ok(), number),
    ),
    (
        "U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from",
        |i| opt(u16::try_from(i.y as usize).ok(), number),
    ),
    (
        "core.option.Option.Insts.CoreDefaultDefault.default",
        |_| opt(Option::<u8>::default(), number),
    ),
    ("alloc.vec.Vec.into_boxed_slice", |i| {
        hex(&i.a.clone().into_boxed_slice())
    }),
    ("core.num.U32.wrapping_div", |i| {
        number((i.x as u32).wrapping_div(i.y as u32))
    }),
    ("core.num.U32.wrapping_rem", |i| {
        number((i.x as u32).wrapping_rem(i.y as u32))
    }),
    ("core.num.U64.wrapping_rem", |i| {
        number(i.x.wrapping_rem(i.y))
    }),
    ("core.option.Option.ok_or_else", |i| {
        let result = i.a.first().copied().ok_or_else(|| {
            let y = i.y as u8;
            assert_ne!(y, u8::MAX);
            y
        });
        match result {
            Ok(x) => pair("1".into(), number(x)),
            Err(x) => pair("0".into(), number(x)),
        }
    }),
    ("core.option.Option.unwrap_or_else", |i| {
        number(i.a.first().copied().unwrap_or_else(|| {
            let y = i.y as u8;
            assert_ne!(y, u8::MAX);
            y
        }))
    }),
    ("core.option.Option.as_ref", |i| {
        opt(i.a.first().copied().as_ref(), number)
    }),
    ("core.slice.Slice.split_at_checked", |i| {
        opt(i.a.split_at_checked(i.y as usize), |(head, tail)| {
            pair(hex(head), hex(tail))
        })
    }),
    (
        "Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter",
        |i| {
            let mut it = IntoIterator::into_iter(i.array::<2>());
            drain(|| it.next(), number, 4)
        },
    ),
    (
        "core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next",
        |i| {
            let mut it = i.array::<4>().into_iter();
            drain(|| it.next(), number, 6)
        },
    ),
    ("core.iter.traits.iterator.Iterator.chain.default", chain),
    (
        "core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next",
        chain,
    ),
    (
        "SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter",
        |i| {
            let mut it = IntoIterator::into_iter(&i.a);
            drain(|| it.next(), number, i.a.len() + 2)
        },
    ),
    ("Slice.Insts.CoreCmpPartialEqArray.eq", |i| {
        flag(<[u8] as PartialEq<[u8; 2]>>::eq(
            i.a.as_slice(),
            &i.array::<2>(),
        ))
    }),
    (
        "core.iter.traits.iterator.Iterator.find_map.default",
        find_map,
    ),
    (
        "core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all",
        all,
    ),
    (
        "core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any",
        any,
    ),
    ("Shared0T.Insts.CoreConvertAsRef.as_ref", |i| {
        hex(<&[u8] as AsRef<[u8]>>::as_ref(&i.a.as_slice()))
    }),
    ("Slice.Insts.CoreConvertAsRefSlice.as_ref", |i| {
        hex(<[u8] as AsRef<[u8]>>::as_ref(i.a.as_slice()))
    }),
];

pub fn names() -> impl Iterator<Item = &'static str> {
    MODELS.iter().map(|(name, _)| *name)
}

thread_local! {
    static IN_ORACLE: Cell<bool> = const { Cell::new(false) };
}

/// Keep expected Rust panics out of stderr while preserving other diagnostics.
pub fn install_panic_hook() {
    let previous = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |info| {
        if !IN_ORACLE.get() {
            previous(info);
        }
    }));
}

pub(crate) fn catch<T>(
    oracle: impl FnOnce() -> T + std::panic::UnwindSafe,
) -> std::thread::Result<T> {
    IN_ORACLE.set(true);
    let result = std::panic::catch_unwind(oracle);
    IN_ORACLE.set(false);
    result
}

pub fn run(run: &mut Run) {
    // The check is in the release-built oracle itself, so overriding Cargo's
    // package profile cannot quietly replace panics with wrapping.
    assert!(
        catch(|| black_box(usize::MAX) + black_box(1)).is_err(),
        "the core oracle must be compiled with overflow checks"
    );
    let numbers = [
        (0, 0),
        (0, 1),
        (1, 1),
        (2, 0),
        (3, 2),
        (4, 2),
        (0x80, 7),
        (0x8000, 8),
        (0x8000_0000, 31),
        (0xffff_ffff, 2),
        (1 << 32, 32),
        (1 << 63, 63),
        (0x100, 64),
        (u64::MAX, 1),
        (u64::MAX, 2),
        (u64::MAX, u64::MAX),
        (usize::MAX as u64, 0),
        (usize::MAX as u64, 2),
        (255, 255),
        (255, 256),
        (0, 65535),
        (0, 65536),
        (3, 1),
        (3, 9),
    ];
    let slices: &[(&[u8], &[u8])] = &[
        (&[], &[]),
        (&[], &[1]),
        (&[1], &[]),
        (&[1], &[1]),
        (&[1], &[2]),
        (&[1, 2], &[1, 2]),
        (&[1, 2], &[1, 3]),
        (&[2, 1], &[1, 2]),
        (&[0, 128, 255], &[3, 0, 5]),
        (&[255, 4, 5, 6, 7], &[1, 2, 3, 4, 5, 6, 7, 8]),
    ];
    for (x, y) in numbers {
        for &(a, b) in slices {
            check(
                run,
                Vector,
                &Case {
                    a: a.to_vec(),
                    b: b.to_vec(),
                    x,
                    y,
                },
            );
        }
    }
    random(run);
}

pub(crate) fn random(run: &mut Run) {
    for _ in 0..run.random {
        let x = run.rng.u64();
        let y = run.rng.u64();
        let len = (x >> 60) as usize;
        let other_len = (y >> 60) as usize;
        let a = run.rng.bytes(len);
        let b = run.rng.bytes(other_len);
        check(run, Rind, &Case { a, b, x, y });
    }
}

fn check(run: &mut Run, from: crate::From, case: &Case) {
    let args = [hex(&case.a), hex(&case.b), number(case.x), number(case.y)];
    for &(model, oracle) in MODELS {
        let want = catch(|| oracle(case)).unwrap_or_else(|_| "panic".to_owned());
        run.check(
            from,
            "Rust core oracle",
            &[model, &args[0], &args[1], &args[2], &args[3]],
            &want,
        );
    }
}
