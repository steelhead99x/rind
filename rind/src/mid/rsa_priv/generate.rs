// Written for Graviola by Joe Birr-Pixton, 2025.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! RSA key generation routines.
//!
//! These run in constant time in the secret primes, revealing only whether
//! each candidate is discarded, and for one trial division discards, the
//! first group of small primes that divides it.
//!
//! All references below are to FIPS186-5:
//! <https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.186-5.pdf>

use super::exponents::{Exponents, PUBLIC_EXPONENT, shift_right_secret};
use super::{MAX_PRIVATE_MODULUS_BYTES, MAX_PRIVATE_MODULUS_WORDS};
use crate::Error;
use crate::low::{self, PosInt, ct};
use crate::mid::rng::RandomSource;
use crate::mid::rsa_key_size::RsaKeySize;

#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "prime_bits() is 1024 to 4096, so bit / 64 < len = prime_bits() / 64 <= MAX_PRIVATE_MODULUS_WORDS and len * 2 is within d"
)]
pub(super) fn generate_key(
    size: RsaKeySize,
    candidate_random: &mut dyn RandomSource,
    checks_random: &mut dyn RandomSource,
) -> Result<super::RsaPrivateKey, Error> {
    let len = size.prime_bits() / 64;

    // 2 ^ (nlen / 2 - 100), the closest p and q may be.
    let mut min_distance = [0u64; MAX_PRIVATE_MODULUS_WORDS];
    let bit = size.prime_bits() - 100;
    min_distance[bit / 64] = 1 << (bit % 64);
    let min_distance: super::RsaPosIntModP = PosInt::from_words(&min_distance[..len])?;

    loop {
        let p = random_prime(size, candidate_random, checks_random)?;
        let (p, q) = loop {
            let q = random_prime(size, candidate_random, checks_random)?;

            if public(p.equals(&q)) == 1 {
                // for the set of `RsaSizes` supported here, choosing p == q
                // means `random` is hosed.
                return Err(Error::RngFailed);
            }

            // arrange that q < p, without revealing which was drawn first.
            let swap = p.less_than(&q);
            let mut words = [[0u64; MAX_PRIVATE_MODULUS_WORDS]; 2];
            let [hi, lo] = &mut words;
            low::bignum_mux(swap, &mut hi[..len], q.as_words(), p.as_words());
            low::bignum_mux(swap, &mut lo[..len], p.as_words(), q.as_words());
            let hi: super::RsaPosIntModP = PosInt::from_words(&hi[..len])?;
            let lo: super::RsaPosIntModP = PosInt::from_words(&lo[..len])?;

            // A.1.3 step 5.4: draw q again if |p - q| <= 2 ^ (nlen / 2 - 100).
            if public(min_distance.less_than(&hi.sub(&lo))) == 1 {
                break (hi, lo);
            }
        };

        let Some(k) = Exponents::derive(p.as_words(), q.as_words()) else {
            // e divides p - 1 or q - 1, or d is too small: throw away both
            // primes and start again.
            continue;
        };

        let iqmp = q.mod_inverse(&p);
        let n: super::RsaPosIntModN = PosInt::mul(&p, &q);

        // `new` checks only what the construction fixes (odd, full-length
        // primes of matching widths), so its branches reveal nothing.
        return super::RsaPrivateKey::new(
            public(p),
            public(q),
            public(PosInt::from_words(&k.d[..len * 2])?),
            public(PosInt::from_words(&k.dp[..len])?),
            public(PosInt::from_words(&k.dq[..len])?),
            public(iqmp),
            public(n),
            PUBLIC_EXPONENT.into(),
        );
    }
}

// Never inlined, so the MXCSR mitigation it holds covers this search and
// everything it calls, as `admin/ct-vartime` counts it. Trial division's
// Barrett reduction vectorizes to `pmuludq` on the candidate.
#[inline(never)]
fn random_prime(
    size: RsaKeySize,
    candidate_random: &mut dyn RandomSource,
    checks_random: &mut dyn RandomSource,
) -> Result<super::RsaPosIntModP, Error> {
    let _mcdt = low::Mcdt::enter();
    loop {
        match random_prime_one(size, candidate_random, checks_random) {
            Ok(Some(candidate)) => return Ok(candidate),
            Ok(None) => continue,
            Err(err) => return Err(err),
        }
    }
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "prime_bits() is 1024 to 4096, so bytes is 128 to 512, within MAX_PRIVATE_MODULUS_BYTES"
)]
fn random_prime_one(
    size: RsaKeySize,
    candidate_random: &mut dyn RandomSource,
    checks_random: &mut dyn RandomSource,
) -> Result<Option<super::RsaPosIntModP>, Error> {
    let bytes = size.prime_bits() / 8;
    let mut buffer = [0u8; MAX_PRIVATE_MODULUS_BYTES];
    candidate_random.fill(&mut buffer[..bytes])?;

    // set top two bits to ensure the product of two primes, n, is the right size.
    buffer[0] |= 0b1100_0000;

    // set bottom bit: an even number (of given `size`) is never prime
    buffer[bytes - 1] |= 0b0000_0001;

    // The top byte is nonzero, so this is `bytes` wide.
    let mut candidate = PosInt::from_bytes(&buffer[..bytes])?;
    ct::secret_slice(candidate.as_mut_words());

    if is_prime(&candidate, size, checks_random)? {
        Ok(Some(candidate))
    } else {
        Ok(None)
    }
}

/// Whether `candidate`, which is above [`tables::SIEVE_BOUND`], is probably prime.
fn is_prime(
    candidate: &MaxPosInt,
    size: RsaKeySize,
    rng: &mut dyn RandomSource,
) -> Result<bool, Error> {
    if has_small_factor(candidate.as_words()) {
        return Ok(false);
    }

    miller_rabin(candidate, size, rng)
}

fn miller_rabin(
    w: &MaxPosInt,
    size: RsaKeySize,
    rng: &mut dyn RandomSource,
) -> Result<bool, Error> {
    // See FIPS186-5 B.3.1:
    // Steps 1 to 3.
    let mr = MillerRabinParams::new(w)?;

    // 4. For i = 1 to iterations do
    for _ in 0..size.miller_rabin_rounds() {
        // Steps 4.1-4.6 inclusive.
        if !mr.check_base(&mr.random_base(rng)?) {
            return Ok(false);
        }
        // 4.7. Continue
    }

    // 5. Return PROBABLY PRIME.
    Ok(true)
}

struct MillerRabinParams<'a> {
    w: &'a MaxPosInt,
    w2: MaxPosInt,
    w3: MaxPosInt,
    a: usize,
    m: MaxPosInt,
    w_0: u64,
    w_montifier: MaxPosInt,
    mont_w1: MaxPosInt,
    mont_one: MaxPosInt,
}

impl<'a> MillerRabinParams<'a> {
    #[expect(
        clippy::indexing_slicing,
        reason = "w is a MaxPosInt, so len <= MAX_PRIVATE_MODULUS_WORDS"
    )]
    fn new(w: &'a MaxPosInt) -> Result<Self, Error> {
        // 1. Let a be the largest integer such that 2 ^ a divides w - 1.
        let w1 = w.sub(&PosInt::word(1));
        let a = w1.count_trailing_zeroes();

        // 2. m = (w - 1) / 2 ^ a.
        let len = w.as_words().len();
        let mut m = [0u64; MAX_PRIVATE_MODULUS_WORDS];
        shift_right_secret(w1.as_words(), a, &mut m[..len]);
        let m = PosInt::from_words(&m[..len])?;

        // Main arithmetic below is done in montgomery form mod w.
        let w_montifier = w.montifier();
        let w_0 = w.mont_neg_inverse();
        let mont_w1 = w1.to_montgomery(&w_montifier, w);
        let mont_one = w.fixed_one().mont_mul(&w_montifier, w, w_0);

        Ok(Self {
            w,
            w2: w.sub(&PosInt::word(2)),
            w3: w.sub(&PosInt::word(3)),
            a,
            m,
            w_0,
            w_montifier,
            mont_w1,
            mont_one,
        })
    }

    /// Steps 4.1 and 4.2: a base `b` with `1 < b < w - 1`.
    ///
    /// Rather than draw `wlen` bits until they fall in range, which would
    /// reveal how far `w` is below a power of two, this draws 64 bits more
    /// and reduces them, so each base is within `2 ^ -64` of uniform.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "w is a MaxPosInt, so bytes <= MAX_PRIVATE_MODULUS_BYTES + 8, the buffer length"
    )]
    fn random_base(&self, rng: &mut dyn RandomSource) -> Result<MaxPosInt, Error> {
        let bytes = self.w.as_words().len() * 8 + 8;
        let mut buffer = [0u8; MAX_PRIVATE_MODULUS_BYTES + 8];
        rng.fill(&mut buffer[..bytes])?;
        let wide = PosInt::<{ MAX_PRIVATE_MODULUS_WORDS * 2 }>::from_bytes(&buffer[..bytes])?;
        // w - 2 - (wide mod (w - 3)) is in [2, w - 2].
        Ok(self.w2.sub(&wide.reduce_even(&self.w3)))
    }

    /// Steps 4.3 to 4.6, returning false for COMPOSITE.
    ///
    /// As aws-lc's `bn_miller_rabin_iteration`, this squares until `wlen`
    /// rather than `a`, which is secret, and exits early only for a
    /// composite.
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "w is a MaxPosInt, so its word count times 64 is at most MAX_PRIVATE_MODULUS_BITS"
    )]
    fn check_base(&self, b: &MaxPosInt) -> bool {
        // 4.3. z = b ^ m mod w.
        let mut z = b.to_montgomery(&self.w_montifier, self.w).mont_exp(
            self.mont_one.clone(),
            &self.m,
            self.w,
            self.w_0,
        );

        // 4.4. If ((z = 1) or (z = w − 1)), then go to step 4.7.
        let mut possibly_prime = z.equals(&self.mont_one) | z.equals(&self.mont_w1);

        // 4.5. For j = 1 to a − 1 do.
        for j in 1..self.w.as_words().len() * 64 {
            // `a`, the power of two in `w - 1`, is secret.
            let at_a = ct::is_zero((j ^ self.a) as u64);
            if public(at_a & (possibly_prime ^ 1)) == 1 {
                break;
            }

            // 4.5.1. z = z ^ 2 mod w.
            z = z.mont_sqr(self.w, self.w_0);

            // 4.5.2. If (z = w − 1), then go to step 4.7.
            possibly_prime |= z.equals(&self.mont_w1);

            // 4.5.3 If (z = 1), then go to step 4.6.
            if public(z.equals(&self.mont_one) & (possibly_prime ^ 1)) == 1 {
                break;
            }
        }

        // 4.6. Return COMPOSITE, unless step 4.7 was reached.
        public(possibly_prime) == 1
    }
}

/// The trial division's tables, built at compile time, where an index out
/// of range or an overflow fails the build.
mod tables {
    #![expect(
        clippy::indexing_slicing,
        clippy::arithmetic_side_effects,
        clippy::cast_possible_truncation,
        reason = "evaluated only at compile time, where a panic fails the build: indices stay below SIEVE_BOUND and PRIME_COUNT, a group's product stays below 2^32 before it takes a prime below 2^14, and each truncation is of a value its width holds"
    )]

    /// Trial division's bound: every odd prime below it is divided out of a
    /// candidate before Miller-Rabin. A composite that reaches Miller-Rabin costs
    /// a full exponentiation, nearly all of key generation's time, and the share
    /// of random odd numbers with no factor below `B` falls as `1 / ln B`.
    pub(super) const SIEVE_BOUND: u32 = 1 << 14;

    /// The odd primes below [`SIEVE_BOUND`].
    const PRIME_COUNT: usize = {
        let composite = sieve();
        let mut count = 0;
        let mut p = 3;
        while p < SIEVE_BOUND as usize {
            count += !composite[p] as usize;
            p += 2;
        }
        count
    };

    /// The primes, packed in order into groups whose products fit in 32 bits, so
    /// a candidate is reduced once per group and each prime then tests that
    /// remainder.
    const GROUP_COUNT: usize = {
        let primes = primes();
        let mut groups = 1;
        let mut product = 1u64;
        let mut i = 0;
        while i < PRIME_COUNT {
            if (product * primes[i] as u64) >> 32 != 0 {
                groups += 1;
                product = 1;
            }
            product *= primes[i] as u64;
            i += 1;
        }
        groups
    };

    /// Each group's product, its Barrett reciprocal `floor((2^64 - 1) /
    /// product)`, and the end of its primes in [`DIVISORS`].
    pub(super) static GROUPS: [Group; GROUP_COUNT] = {
        let primes = primes();
        let mut groups = [Group {
            modulus: 0,
            reciprocal: 0,
            end: 0,
        }; GROUP_COUNT];
        let mut g = 0;
        let mut product = 1u64;
        let mut i = 0;
        while i <= PRIME_COUNT {
            if i == PRIME_COUNT || (product * primes[i] as u64) >> 32 != 0 {
                groups[g] = Group {
                    modulus: product as u32,
                    reciprocal: u64::MAX / product,
                    end: i as u16,
                };
                g += 1;
                product = 1;
            }
            if i < PRIME_COUNT {
                product *= primes[i] as u64;
            }
            i += 1;
        }
        groups
    };

    /// Each prime `p`, as the test of `p | r` for `r < 2^32` by multiplying by
    /// `p^-1 mod 2^32`, which maps the multiples of `p` onto
    /// `0..=floor((2^32 - 1) / p)` and every other `r` above it (Granlund and
    /// Montgomery, "Division by invariant integers using multiplication", 1994,
    /// section 9; Hacker's Delight, 2nd edition, section 10-17).
    pub(super) static DIVISORS: [Divisor; PRIME_COUNT] = {
        let primes = primes();
        let mut divisors = [Divisor {
            inverse: 0,
            limit: 0,
        }; PRIME_COUNT];
        let mut i = 0;
        while i < PRIME_COUNT {
            let p = primes[i];
            // Newton's iteration doubles the correct low bits of `p^-1` from
            // the three that `p * p = 1 mod 8` gives.
            let mut inverse = p;
            let mut step = 0;
            while step < 4 {
                inverse = inverse.wrapping_mul(2u32.wrapping_sub(p.wrapping_mul(inverse)));
                step += 1;
            }
            assert!(p.wrapping_mul(inverse) == 1);
            divisors[i] = Divisor {
                inverse,
                limit: u32::MAX / p,
            };
            i += 1;
        }
        divisors
    };

    #[derive(Clone, Copy)]
    pub(super) struct Group {
        pub(super) modulus: u32,
        pub(super) reciprocal: u64,
        pub(super) end: u16,
    }

    #[derive(Clone, Copy)]
    pub(super) struct Divisor {
        pub(super) inverse: u32,
        pub(super) limit: u32,
    }

    /// Eratosthenes' sieve of the odd numbers below [`SIEVE_BOUND`], at compile
    /// time: `true` marks a composite.
    #[cfg_attr(coverage_nightly, coverage(off))] // const-evaluated only
    const fn sieve() -> [bool; SIEVE_BOUND as usize] {
        let mut composite = [false; SIEVE_BOUND as usize];
        let mut p = 3;
        while p * p < SIEVE_BOUND as usize {
            if !composite[p] {
                let mut j = p * p;
                while j < SIEVE_BOUND as usize {
                    composite[j] = true;
                    j += 2 * p;
                }
            }
            p += 2;
        }
        composite
    }

    /// The odd primes below [`SIEVE_BOUND`], in order.
    #[cfg_attr(coverage_nightly, coverage(off))] // const-evaluated only
    const fn primes() -> [u32; PRIME_COUNT] {
        let composite = sieve();
        let mut primes = [0; PRIME_COUNT];
        let mut i = 0;
        let mut p = 3;
        while p < SIEVE_BOUND as usize {
            if !composite[p] {
                primes[i] = p as u32;
                i += 1;
            }
            p += 2;
        }
        primes
    }
}

use tables::{DIVISORS, Divisor, GROUPS, Group};

/// Whether an odd prime below [`tables::SIEVE_BOUND`] divides the number whose
/// little-endian words are `words`.
///
/// Each group's remainder and its primes' tests run in constant time. A group
/// that finds a factor ends the search, as aws-lc's trial division ends at
/// the first prime that divides (`bn_trial_division`), so a discarded
/// candidate also reveals the first group that divides it. Candidates are
/// drawn independently, so this says nothing about the primes kept, and a
/// candidate that survives runs every group.
#[expect(
    clippy::indexing_slicing,
    reason = "each group's end is at most PRIME_COUNT, and ends rise, so start..end is within DIVISORS"
)]
fn has_small_factor(words: &[u64]) -> bool {
    let mut start = 0;
    for group in &GROUPS {
        let r = group.remainder(words);
        let end = usize::from(group.end);
        let mut found = 0u32;
        for divisor in &DIVISORS[start..end] {
            found |= divisor.divides(r);
        }
        if public(found) != 0 {
            return true;
        }
        start = end;
    }
    false
}

impl Divisor {
    /// 1 if the prime divides `r`, else 0, in constant time.
    fn divides(&self, r: u32) -> u32 {
        u32::from(r.wrapping_mul(self.inverse) <= self.limit)
    }
}

impl Group {
    /// `words mod modulus`, by Horner's rule over 32-bit halves, most
    /// significant first, in constant time.
    fn remainder(&self, words: &[u64]) -> u32 {
        let mut r = 0u32;
        for word in words.iter().rev() {
            r = self.reduce(u64::from(r) << 32 | word >> 32);
            r = self.reduce(u64::from(r) << 32 | (word & 0xffff_ffff));
        }
        r
    }

    /// `x mod modulus` for `x < modulus * 2^32`. Barrett's estimate of the
    /// quotient is at most two short, since `reciprocal` is less than one
    /// below `2^64 / modulus` and `x / 2^64` is below one; two conditional
    /// subtractions finish it, each taking its mask from the borrow of a
    /// value below `2^34`.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::cast_possible_truncation,
        reason = "the u128 product of two u64s fits; its top half fits in u64; the remainder is below modulus < 2^32"
    )]
    fn reduce(&self, x: u64) -> u32 {
        let modulus = u64::from(self.modulus);
        let q = ((u128::from(x) * u128::from(self.reciprocal)) >> 64) as u64;
        let mut r = x.wrapping_sub(q.wrapping_mul(modulus));
        for _ in 0..2 {
            let t = r.wrapping_sub(modulus);
            r = t.wrapping_add(modulus & (t >> 63).wrapping_neg());
        }
        r as u32
    }
}

type MaxPosInt = PosInt<MAX_PRIVATE_MODULUS_WORDS>;

/// Declassifies a decision this module reveals by branching on it.
fn public<T>(v: T) -> T {
    ct::into_public(v)
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;
    use crate::high::hash::Sha256;
    use crate::high::hmac_drbg::HmacDrbg;
    use crate::mid::rng::{ChainRandomSource, SliceRandomSource, SystemRandom};

    fn read_hex_from_file(data: &str) -> Vec<u8> {
        data.split_whitespace()
            .flat_map(|line| {
                (0..line.len())
                    .step_by(2)
                    .map(|i| u8::from_str_radix(&line[i..i + 2], 16).unwrap())
            })
            .collect()
    }

    fn read_hex_lines_from_file(data: &str) -> impl Iterator<Item = Vec<u8>> + '_ {
        data.lines()
            .filter(|line| !line.starts_with("#"))
            .map(|line| {
                (0..line.len())
                    .step_by(2)
                    .map(|i| u8::from_str_radix(&line[i..i + 2], 16).unwrap())
                    .collect()
            })
    }

    /// `words mod p` by long division, sharing no code with the sieve's.
    fn naive_mod(words: &[u64], p: u64) -> u64 {
        words
            .iter()
            .rev()
            .fold(0u128, |r, &w| ((r << 64) | u128::from(w)) % u128::from(p)) as u64
    }

    /// The odd primes below the bound, by trial division.
    fn small_primes() -> Vec<u64> {
        (3..u64::from(tables::SIEVE_BOUND))
            .step_by(2)
            .filter(|&n| {
                (3..n)
                    .step_by(2)
                    .take_while(|d| d * d <= n)
                    .all(|d| n % d != 0)
            })
            .collect()
    }

    /// The sieve's verdict matches long division by every odd prime below the
    /// bound, for random odd numbers of each width keys take.
    #[test]
    fn sieve_matches_long_division() {
        let primes = small_primes();
        assert_eq!(DIVISORS.len(), primes.len());
        assert_eq!(primes.last(), Some(&16381));

        let mut rng = HmacDrbg::<Sha256>::new(b"sieve", b"", b"");
        let mut checked = 0;
        for words in [16, 24, 32, 48, 64] {
            for _ in 0..100 {
                let mut bytes = vec![0u8; words * 8];
                rng.fill(&mut bytes).unwrap();
                let x: Vec<u64> = bytes
                    .chunks(8)
                    .map(|c| u64::from_le_bytes(c.try_into().unwrap()) | 1)
                    .collect();
                let want = primes.iter().any(|&p| naive_mod(&x, p) == 0);
                assert_eq!(has_small_factor(&x), want);
                checked += usize::from(want);
            }
        }
        // Random odd numbers have a factor below 2^14 about 88% of the time.
        assert!(checked > 400, "{checked}");
    }

    /// Each group's remainder matches long division by its product, at each
    /// width keys take, for random words and for all ones, where Barrett's
    /// estimate falls furthest short; and each prime's test matches `%` on
    /// the multiples and neighbours that bound its range, so no group's
    /// verdict hides behind an earlier one's.
    #[test]
    fn sieve_groups_match_long_division() {
        let primes = small_primes();
        let mut rng = HmacDrbg::<Sha256>::new(b"sieve groups", b"", b"");
        let mut start = 0;
        for group in &GROUPS {
            let end = usize::from(group.end);
            let modulus = u64::from(group.modulus);
            assert_eq!(primes[start..end].iter().product::<u64>(), modulus);
            for words in [16, 24, 32, 48, 64] {
                let mut bytes = vec![0u8; words * 8];
                rng.fill(&mut bytes).unwrap();
                let random: Vec<u64> = bytes
                    .chunks(8)
                    .map(|c| u64::from_le_bytes(c.try_into().unwrap()))
                    .collect();
                for x in [random, vec![u64::MAX; words]] {
                    assert_eq!(
                        u64::from(group.remainder(&x)),
                        naive_mod(&x, modulus),
                        "{modulus}"
                    );
                }
            }
            for (divisor, &p) in DIVISORS[start..end].iter().zip(&primes[start..end]) {
                let p = p as u32;
                let top = u32::MAX / p * p;
                for r in [
                    0,
                    1,
                    p - 1,
                    p,
                    p + 1,
                    2 * p,
                    top - 1,
                    top,
                    top.wrapping_add(1),
                    u32::MAX,
                ] {
                    assert_eq!(divisor.divides(r), u32::from(r % p == 0), "{r} mod {p}");
                }
            }
            start = end;
        }
        assert_eq!(start, primes.len());
    }

    #[test]
    fn test_hosed_rng() {
        // candidate rng
        assert_eq!(
            generate_key(
                RsaKeySize::Rsa2048,
                &mut SliceRandomSource(&[]),
                &mut SystemRandom
            )
            .err(),
            Some(Error::RngFailed)
        );
        // MR base rng
        assert_eq!(
            generate_key(
                RsaKeySize::Rsa2048,
                &mut SystemRandom,
                &mut SliceRandomSource(&[]),
            )
            .err(),
            Some(Error::RngFailed)
        );
    }

    #[test]
    fn test_p_q_equal() {
        // get one prime from this test vector and duplicate it.
        let mut bytes = read_hex_from_file(include_str!(
            "../../testdata/rsa.phi-not-coprime-e.2048.txt"
        ));

        assert_eq!(bytes.len(), 256);
        bytes.drain(128..);

        for i in 0..128 {
            bytes.push(bytes[i]);
        }

        let mut candidate_source = SliceRandomSource(&bytes);
        assert_eq!(
            generate_key(
                RsaKeySize::Rsa2048,
                &mut candidate_source,
                &mut SystemRandom
            )
            .err(),
            Some(Error::RngFailed),
        );
    }

    /// `x + step`, for a step that does not carry out of the last two bytes.
    fn offset(x: &[u8], step: u16) -> Vec<u8> {
        let (head, tail) = x.split_at(x.len() - 2);
        let tail = u16::from_be_bytes(tail.try_into().unwrap()) + step;
        [head, &tail.to_be_bytes()].concat()
    }

    #[test]
    fn test_p_q_close() {
        let mut p = read_hex_from_file(include_str!(
            "../../testdata/rsa.phi-not-coprime-e.2048.txt"
        ));
        p.truncate(128);

        // The next prime after p, far within 2 ^ 924 of it.
        let close = offset(&p, 814);
        assert_eq!(
            is_prime(
                &PosInt::from_bytes(&close).unwrap(),
                RsaKeySize::Rsa2048,
                &mut HmacDrbg::<Sha256>::new(b"", b"", b"")
            ),
            Ok(true)
        );

        // A prime below p by about 2 ^ 1008, which completes a key with p.
        let mut far = p.clone();
        far[1] ^= 1;
        let far = offset(&far, 346);

        let candidates = [&p[..], &close, &far].concat();
        let key = generate_key(
            RsaKeySize::Rsa2048,
            &mut SliceRandomSource(&candidates),
            &mut SystemRandom,
        )
        .unwrap();

        // p is kept and only q is drawn again.
        let p = PosInt::from_bytes(&p).unwrap();
        let far = PosInt::from_bytes(&far).unwrap();
        assert_eq!(public(key.p.equals(&p) & key.q.equals(&far)), 1);
    }

    #[test]
    fn test_phi_not_coprime_e() {
        let bytes = read_hex_from_file(include_str!(
            "../../testdata/rsa.phi-not-coprime-e.2048.txt"
        ));

        let mut fixed_source = SliceRandomSource(&bytes);
        let mut retry_source = SystemRandom;
        let mut candidate_source = ChainRandomSource::First(&mut fixed_source, &mut retry_source);
        let mut witness_source = SystemRandom;

        generate_key(
            RsaKeySize::Rsa2048,
            &mut candidate_source,
            &mut witness_source,
        )
        .unwrap();
    }

    // aws-lc's Miller-Rabin rounds, each a candidate and one base, among
    // them bases of 1 and w - 1 and candidates of a few bits.
    #[test]
    fn aws_lc_miller_rabin() {
        for test in
            crate::test::file_test::tests("aws-lc/crypto/fipsmodule/bn/test/miller_rabin_tests.txt")
        {
            let number = |name| {
                let hex = test.str(name);
                let hex = if hex.len() % 2 == 1 {
                    format!("0{hex}")
                } else {
                    hex.to_string()
                };
                MaxPosInt::from_bytes(&hex::decode(hex).unwrap()).unwrap()
            };
            let w = number("W");
            let mr = MillerRabinParams::new(&w).unwrap();
            let expected = match test.str("Result") {
                "PossiblyPrime" => true,
                "Composite" => false,
                other => panic!("{test}: unexpected result {other}"),
            };
            assert_eq!(mr.check_base(&number("B")), expected, "{test}");
        }
    }

    #[test]
    fn test_valid_primes() {
        for line in read_hex_lines_from_file(include_str!("../../testdata/valid-primes.txt")) {
            let candidate = PosInt::from_bytes(&line).unwrap();
            assert_eq!(
                is_prime(
                    &candidate,
                    RsaKeySize::Rsa2048,
                    &mut HmacDrbg::<Sha256>::new(b"", b"", b"")
                ),
                Ok(true)
            );
        }
    }

    #[test]
    fn test_invalid_primes() {
        for line in read_hex_lines_from_file(include_str!("../../testdata/invalid-primes.txt")) {
            let candidate = PosInt::from_bytes(&line).unwrap();
            assert_eq!(
                is_prime(
                    &candidate,
                    RsaKeySize::Rsa2048,
                    &mut HmacDrbg::<Sha256>::new(b"", b"", b"")
                ),
                Ok(false)
            );
        }
    }
}
