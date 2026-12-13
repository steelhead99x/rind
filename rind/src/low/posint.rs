// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use core::ops::{Deref, DerefMut};

use crate::Error;
use crate::low;

#[derive(Clone, Debug)]
pub(crate) struct PosInt<const N: usize> {
    words: [u64; N],
    used: usize,
}

impl<const N: usize> PosInt<N> {
    /// Makes a minimum-width zero.
    pub(crate) fn zero() -> Self {
        Self {
            words: [0; N],
            used: 0,
        }
    }

    /// Makes a minimum-width, single-word value.
    pub(crate) fn word(w: u64) -> Self {
        let mut r = Self::zero();
        #[expect(
            clippy::unwrap_used,
            reason = "a zero uses no words, and every width rind makes is nonzero, so one word fits"
        )]
        r.push_word(w).unwrap();
        r
    }

    /// Makes a minimum-width one.
    pub(crate) fn one() -> Self {
        let mut r = Self::zero();
        r.words[0] = 1;
        r.used = 1;
        r
    }

    /// Makes a one, but at the width of `self`.
    pub(crate) fn fixed_one(&self) -> Self {
        let mut one = Self::one();
        one.expand(self);
        one
    }

    /// Widen `self` to `other`.
    pub(crate) fn expand(&mut self, other: &Self) {
        // nb, self and other are both of type `Self`, so they have
        // the same size backing store, and `self` has zero words above
        // its used words. inductively that means this is safe.
        // compare this with `widen()`.
        self.used = other.used;
    }

    /// Replaces top word with `word` and increases `used`.
    ///
    /// This means `Self::zero().push_word(1)` == `Self::one()`,
    /// and notably that is not the same as `1 << 64`!
    #[expect(
        clippy::indexing_slicing,
        clippy::arithmetic_side_effects,
        reason = "used < N was checked above"
    )]
    fn push_word(&mut self, word: u64) -> Result<(), Error> {
        if self.used == N {
            return Err(Error::WrongLength);
        }

        self.words[self.used] = word;
        self.used += 1;
        Ok(())
    }

    /// Makes a value from little-endian `words`, `words.len()` wide.
    // Checks the length rather than `?` on `get_mut`, whose translation
    // Lean cannot check, so `proofs/` can prove RSA's key loading.
    pub(crate) fn from_words(words: &[u64]) -> Result<Self, Error> {
        if words.len() > N {
            return Err(Error::WrongLength);
        }
        let mut r = Self::zero();
        r.words[..words.len()].copy_from_slice(words);
        r.used = words.len();
        Ok(r)
    }

    // Indexes rather than taking `rchunks_exact` and returning early from
    // its loop, which Aeneas cannot translate, so `proofs/` can prove RSA's
    // encoding.
    #[allow(
        clippy::needless_range_loop,
        reason = "indexes, for Aeneas, as the comment above says"
    )]
    #[expect(
        clippy::indexing_slicing,
        clippy::arithmetic_side_effects,
        clippy::unwrap_used,
        reason = "N words fit in memory, so 8 * N does not overflow; bytes.len() <= 8 * N after the check, so i < full <= N, 8 <= end <= bytes.len(), and each slice is 8 bytes long"
    )]
    pub(crate) fn from_bytes(bytes: &[u8]) -> Result<Self, Error> {
        let bytes = trim_leading_zeroes(bytes);
        if bytes.len() > N * 8 {
            return Err(Error::WrongLength);
        }

        let mut r = Self::zero();
        let full = bytes.len() / 8;
        for i in 0..full {
            let end = bytes.len() - i * 8;
            r.words[i] = u64::from_be_bytes(bytes[end - 8..end].try_into().unwrap());
        }
        r.used = full;

        // The rest is the top word, whose leading byte is nonzero.
        let mut top = 0;
        for i in 0..bytes.len() % 8 {
            top = (top << 8) | (bytes[i] as u64);
        }
        if top != 0 {
            r.push_word(top)?;
        }

        Ok(r)
    }

    /// Like `from_bytes`, for secret `bytes`: it reads none of them through
    /// a branch or an index, so the value is as wide as `bytes`, leading
    /// zeroes included, and `fit` sets the width it needs.
    // Indexes, as `to_bytes_fixed` does, which Aeneas can translate, so
    // `proofs/` can prove RSA's public operation on AVX-512 IFMA.
    #[allow(
        clippy::needless_range_loop,
        reason = "indexes, for Aeneas, as the comment above says"
    )]
    #[expect(
        clippy::indexing_slicing,
        clippy::arithmetic_side_effects,
        reason = "N words fit in memory, so 8 * N does not overflow; excess < bytes.len(); after that bytes.len() <= 8 * N, so i < len gives i / 8 < N and len - 1 - i < len"
    )]
    pub(crate) fn from_secret_bytes(bytes: &[u8]) -> Result<Self, Error> {
        // Bytes beyond the words fit only if all are zero, as aws-lc's
        // `BN_bin2bn` accepts, so the check reveals only whether the value is
        // too wide to be valid.
        let bytes = if bytes.len() > N * 8 {
            let excess = bytes.len() - N * 8;
            let mut high = 0u8;
            for i in 0..excess {
                high |= bytes[i];
            }
            // `eq`, a `bool`, where Aeneas reads `==` as a proposition.
            if !low::ct::into_public(high.eq(&0)) {
                return Err(Error::WrongLength);
            }
            &bytes[excess..]
        } else {
            bytes
        };

        let mut r = Self::zero();
        let len = bytes.len();
        for i in 0..len {
            r.words[i / 8] |= (bytes[len - 1 - i] as u64) << (8 * (i % 8));
        }
        r.used = len.div_ceil(8);
        Ok(r)
    }

    /// Sets the width to `words`, returning 1 if the value fits in it and 0
    /// if not, without branching on the value. A value that does not fit
    /// loses its words above `words`.
    ///
    /// This and the other predicates on a possibly secret value return a
    /// word, 0 or 1, rather than a bool: PowerPC keeps a bool in a condition
    /// register bit, and without `isel` makes it a value with a branch.
    #[must_use]
    // Indexes rather than skipping and taking `iter_mut`, which Aeneas
    // cannot translate, so `proofs/` can prove RSA's private key loading.
    #[expect(
        clippy::indexing_slicing,
        reason = "i < used <= N, the type's invariant"
    )]
    pub(crate) fn fit(&mut self, words: usize) -> u64 {
        assert!(words <= N);
        let mut high = 0;
        for i in words..self.used {
            high |= self.words[i];
            self.words[i] = 0;
        }
        self.used = words;
        low::ct::is_zero(high)
    }

    // Indexes rather than zipping reversed `as_chunks_mut`, which Aeneas
    // cannot translate, so `proofs/` can prove RSA's encoding.
    #[expect(
        clippy::indexing_slicing,
        clippy::arithmetic_side_effects,
        reason = "used <= N words fit in memory, so 8 * used does not overflow; out is 8 * used bytes and i < used, so 8 <= end <= out.len()"
    )]
    #[allow(
        clippy::needless_range_loop,
        reason = "Aeneas cannot translate the iterator it suggests"
    )]
    pub(crate) fn to_bytes<'a>(&self, out: &'a mut [u8]) -> Result<&'a [u8], Error> {
        let required_bytes = self.used * 8;
        let Some(out) = out.get_mut(..required_bytes) else {
            return Err(Error::WrongLength);
        };

        for i in 0..self.used {
            let end = required_bytes - i * 8;
            out[end - 8..end].copy_from_slice(&self.words[i].to_be_bytes());
        }

        Ok(out)
    }

    /// Writes the low `out.len()` bytes of the value to `out`, big-endian,
    /// reading the same words whatever the value.
    // Indexes, as `to_bytes` does, which Aeneas can translate.
    #[expect(
        clippy::indexing_slicing,
        clippy::arithmetic_side_effects,
        reason = "i < len = out.len(), so len - 1 - i < len, and the word index is checked below N"
    )]
    pub(crate) fn to_bytes_fixed(&self, out: &mut [u8]) {
        let len = out.len();
        for i in 0..len {
            let word = if i / 8 < N { self.words[i / 8] } else { 0 };
            out[len - 1 - i] = (word >> (8 * (i % 8))) as u8;
        }
    }

    /// Like `to_bytes`, but guarantees a zero byte prefix.
    ///
    /// This means, if the result is used in an ASN.1 encoded integer, the encoding
    /// is positive.
    #[expect(
        clippy::indexing_slicing,
        clippy::arithmetic_side_effects,
        reason = "used <= N words fit in memory, so 8 * used + 1 does not overflow, and out is that many bytes, at least one"
    )]
    pub(crate) fn to_bytes_asn1<'a>(&self, out: &'a mut [u8]) -> Result<&'a mut [u8], Error> {
        let required_bytes = self.used * 8 + 1;
        let out = out.get_mut(..required_bytes).ok_or(Error::WrongLength)?;

        out[0] = 0x00;
        {
            let (_, val) = out.split_at_mut(1);

            let (chunks, _) = val.as_chunks_mut::<8>();
            for (chunk, word) in chunks.iter_mut().rev().zip(self.as_words().iter()) {
                chunk.copy_from_slice(&word.to_be_bytes());
            }
        }

        Ok(out)
    }

    pub(crate) fn len_bytes(&self) -> usize {
        self.len_bits().wrapping_add(7) / 8
    }

    pub(crate) fn len_bits(&self) -> usize {
        low::bignum_bitsize(self.as_words())
    }

    pub(crate) fn count_trailing_zeroes(&self) -> usize {
        low::bignum_ctz(self.as_words())
    }

    /// 1 if `self` is even, else 0.
    pub(crate) fn is_even(&self) -> u64 {
        low::ct::opaque((self.words[0] & 1) ^ 1)
    }

    /// 1 if `gcd(self, other)` is one, else 0.
    #[expect(
        clippy::indexing_slicing,
        clippy::arithmetic_side_effects,
        reason = "N <= MAX_SCRATCH_WORDS, asserted at compile time, so N + N fits tmp"
    )]
    pub(crate) fn is_coprime(&self, other: &Self) -> u64 {
        const { assert!(N <= MAX_SCRATCH_WORDS) };
        // On the stack, so nothing derived from a key outlives the call.
        let mut tmp = [0u64; 2 * MAX_SCRATCH_WORDS];
        low::bignum_coprime(self.as_words(), other.as_words(), &mut tmp[..N + N])
    }

    /// The significant words.
    pub(crate) fn as_words(&self) -> &[u64] {
        &self.words[..self.used]
    }

    pub(crate) fn as_mut_words(&mut self) -> &mut [u64] {
        &mut self.words[..self.used]
    }

    /// This is `as_words()`, but taking the length of `len`.
    ///
    /// This is safe assuming `len.used` is in range (a fundamental invariant in this type)
    /// because `len` and `self` share the same type.
    pub(crate) fn as_words_with_len_of(&self, len: &Self) -> &[u64] {
        &self.words[..len.used]
    }

    /// 1 if `self` equals `other`, else 0, in constant time.
    pub(crate) fn equals(&self, other: &Self) -> u64 {
        u64::from(low::bignum_eq(self.as_words(), other.as_words()))
    }

    #[cfg(test)]
    pub(crate) fn pub_equals(&self, other: &Self) -> bool {
        // eliminate trailing zero words, which we can do here
        // because this is a `pub_` function
        let mut s_used = self.used;
        while s_used != 0 {
            if self.words[s_used - 1] == 0 {
                s_used -= 1;
            } else {
                break;
            }
        }

        let mut o_used = other.used;
        while o_used != 0 {
            if other.words[o_used - 1] == 0 {
                o_used -= 1;
            } else {
                break;
            }
        }

        self.words[..s_used] == other.words[..o_used]
    }

    /// 1 if `self` < `other`, else 0.
    pub(crate) fn less_than(&self, other: &Self) -> u64 {
        low::ct::opaque(low::bignum_cmp_lt(self.as_words(), other.as_words()))
    }

    /// Returns the "montifier" for arithmetic mod `self`: M^2 mod self.
    #[must_use]
    pub(crate) fn montifier(&self) -> Self {
        let mut tmp = Self::zero();
        tmp.used = self.used;
        let mut montifier = Self::zero();
        montifier.used = self.used;
        low::bignum_montifier(
            montifier.as_mut_words(),
            self.as_words(),
            tmp.as_mut_words(),
        );
        montifier
    }

    /// Returns [`Self::montifier`] for a public `self` with a nonzero top
    /// word, faster: it runs in variable time. A zero top word gives zero.
    ///
    /// This divides as aws-lc does: from 2^(64 * (width - 1)), which is below
    /// `self`, each of width + 1 steps of long division multiplies by 2^64,
    /// ending at M^2 mod `self`.
    #[must_use]
    // Indexes, and shifts word pairs as `u128`s, rather than calling
    // closures, which Aeneas cannot translate, so `proofs/` can prove RSA's
    // key loading.
    #[expect(
        clippy::indexing_slicing,
        clippy::arithmetic_side_effects,
        reason = "k = used <= N, the type's invariant, and k >= 1 past the early return, which reads words[k - 1] only when k > 0; i - 1 is read only for i > 0, i + 1 only below k, and k + 1 fits as N words fit in memory"
    )]
    pub(crate) fn pub_montifier(&self) -> Self {
        let k = self.used;
        if k == 0 || self.words[k - 1] == 0 {
            return Self::zero();
        }

        // Shift both so the divisor's top bit is set, as `mul_word_mod` needs.
        let shift = self.words[k - 1].leading_zeros();
        let mut d = Self::zero();
        d.used = k;
        for i in 0..k {
            let below = if i > 0 { self.words[i - 1] } else { 0 };
            let pair = (u128::from(self.words[i]) << 64) | u128::from(below);
            d.words[i] = ((pair << shift) >> 64) as u64;
        }
        let mut r = Self::zero();
        r.used = k;
        r.words[k - 1] = 1 << shift;

        for _ in 0..k + 1 {
            mul_word_mod(r.as_mut_words(), d.as_words());
        }

        for i in 0..k {
            let above = if i + 1 < k { r.words[i + 1] } else { 0 };
            let pair = (u128::from(above) << 64) | u128::from(r.words[i]);
            r.words[i] = (pair >> shift) as u64;
        }
        r
    }

    /// Bring `self` into montgomery domain, self * M^2 * M^-1 mod n
    #[must_use]
    pub(crate) fn to_montgomery(&self, montifier: &Self, n: &Self) -> Self {
        self.mont_mul(montifier, n, n.mont_neg_inverse())
    }

    #[must_use]
    pub(crate) fn mont_neg_inverse(&self) -> u64 {
        // The inverse's low word depends only on the low word.
        let mut n0 = [0];
        low::bignum_negmodinv(&mut n0, &self.words[..1]);
        n0[0]
    }

    /// Return `self` ^ 2 in montgomery domain, self ^ 2 * M^-1 mod n.
    ///
    /// `n0` is `n.mont_neg_inverse()`.
    #[must_use]
    pub(crate) fn mont_sqr(&self, n: &Self, n0: u64) -> Self {
        let mut r = Self::zero();
        self.mont_sqr_into(&mut r, n, n0);
        r
    }

    /// Variant of `mont_sqr` that writes the result to `out`, so a loop can
    /// alternate between two values rather than copy each result.
    pub(crate) fn mont_sqr_into(&self, out: &mut Self, n: &Self, n0: u64) {
        out.used = n.used;
        low::mont_sqr(
            out.as_mut_words(),
            self.as_words_with_len_of(n),
            n.as_words(),
            n0,
        );
    }

    /// Return `self` * v in montgomery domain, self * v * M^-1 mod n.
    ///
    /// `n0` is `n.mont_neg_inverse()`.
    #[must_use]
    pub(crate) fn mont_mul(&self, v: &Self, n: &Self, n0: u64) -> Self {
        let mut r = Self::zero();
        self.mont_mul_into(v, &mut r, n, n0);
        r
    }

    /// Variant of `mont_mul` that writes the result to `out`, as
    /// `mont_sqr_into` does.
    pub(crate) fn mont_mul_into(&self, v: &Self, out: &mut Self, n: &Self, n0: u64) {
        out.used = n.used;
        low::mont_mul(
            out.as_mut_words(),
            self.as_words_with_len_of(n),
            v.as_words_with_len_of(n),
            n.as_words(),
            n0,
        );
    }

    #[must_use]
    fn mont_redc<const M: usize>(&self, n: &PosInt<M>) -> PosInt<M> {
        let mut tmp = PosInt::<M>::zero();
        tmp.used = n.used;
        low::bignum_montredc(
            tmp.as_mut_words(),
            self.as_words(),
            n.as_words(),
            n.as_words().len() as u64,
        );
        tmp
    }

    /// Reduce `self` mod `n`.
    ///
    /// `n` must be odd.
    /// `n_montifier` is `n.montifier()`.
    #[must_use]
    pub(crate) fn reduce<const M: usize>(
        &self,
        n: &PosInt<M>,
        n_montifier: &PosInt<M>,
    ) -> PosInt<M> {
        assert!(M < N);
        // do this by montgomery reduction (leaving one inverse-M term) then multiply out M
        self.mont_redc(n).to_montgomery(n_montifier, n)
    }

    /// Bring `self` out of montgomery domain, self * M^-1 mod n.
    #[must_use]
    #[allow(
        clippy::wrong_self_convention,
        reason = "the inverse of `to_montgomery`, named to pair with it"
    )]
    pub(crate) fn from_montgomery(self, n: &Self) -> Self {
        // On x86_64, `mont_mul` by one measured faster than s2n-bignum's
        // generic `bignum_demont`, and the portable `bignum_demont` takes
        // only group orders.
        #[cfg(not(rind_backend = "aarch64"))]
        return self.mont_mul(&n.fixed_one(), n, n.mont_neg_inverse());

        #[cfg(rind_backend = "aarch64")]
        {
            let mut demont = Self::zero();
            demont.used = n.used;
            low::bignum_demont(demont.as_mut_words(), self.as_words(), n.as_words());
            demont
        }
    }

    /// Returns a * b
    #[must_use]
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "a.used + b.used <= N + N <= M, asserted above, and M words fit in memory"
    )]
    pub(crate) fn mul<const M: usize>(a: &Self, b: &Self) -> PosInt<M> {
        assert!(M >= N + N);
        let mut r = PosInt::<M>::zero();
        r.used = a.used + b.used;
        low::bignum_mul(r.as_mut_words(), a.as_words(), b.as_words());
        r
    }

    /// Computes `x` and `y`, as [`Self::mod_exp`] does: two at once by
    /// aws-lc's dual RSAZ where it is the fastest, on x86_64 CPUs with
    /// AVX-512 IFMA, for moduli of 24 or 32 words each, and exponents
    /// no wider.
    // Two arguments and a tuple, not arrays mapped by closures, which Aeneas
    // cannot translate, so `proofs/` can prove RSA's private operation.
    pub(crate) fn mod_exp_pair(x: ModExp<'_, N>, y: ModExp<'_, N>) -> (Self, Self) {
        #[cfg(rind_backend = "x86_64")]
        if let Some(rsaz) = Self::rsaz_pair(&x, &y) {
            return Self::mod_exp_pair_rsaz(rsaz, &x, &y);
        }

        (
            x.base.mod_exp(x.e, x.n, x.n_montifier, x.n_0),
            y.base.mod_exp(y.e, y.n, y.n_montifier, y.n_0),
        )
    }

    /// aws-lc's dual RSAZ, where the CPU runs it for moduli as wide as `x`'s
    /// and `y`'s are, both alike, and exponents no wider.
    #[cfg(rind_backend = "x86_64")]
    fn rsaz_pair(x: &ModExp<'_, N>, y: &ModExp<'_, N>) -> Option<low::RsazAvx512> {
        let k = x.n.used;
        if y.n.used != k || x.e.used > k || y.e.used > k {
            return None;
        }
        low::RsazAvx512::check(k)
    }

    /// [`Self::mod_exp_pair`] by aws-lc's dual RSAZ, which takes every word
    /// of `e` to `n`'s width, so the trace depends on none of the values.
    #[cfg(rind_backend = "x86_64")]
    fn mod_exp_pair_rsaz(
        rsaz: low::RsazAvx512,
        x: &ModExp<'_, N>,
        y: &ModExp<'_, N>,
    ) -> (Self, Self) {
        let k = x.n.used;
        // Each word above `used` is zero.
        let (mut r0, mut r1) = (Self::zero(), Self::zero());
        r0.used = k;
        r1.used = k;
        rsaz.mod_exp(
            [&mut r0.words[..k], &mut r1.words[..k]],
            [x, y].map(|x| low::Operands {
                x: &x.base.words[..k],
                e: &x.e.words[..k],
                m: &x.n.words[..k],
                rr: &x.n_montifier.words[..k],
                n0: x.n_0,
            }),
        );
        (r0, r1)
    }

    /// Computes `self` ^ `e` mod `n`.
    ///
    /// `self` is not in the montgomery domain, and neither is the result.
    ///
    /// `n_montifier` is `n.montifier()`.
    /// `n_0` is `n.mont_neg_inverse()`.
    ///
    /// This is done in a side-channel-free way, with respect to the values of `self`, `e`,
    /// `n` and `n_0`.  The instruction trace depends only on `e.used` and `n.used`.
    fn mod_exp(&self, e: &Self, n: &Self, n_montifier: &Self, n_0: u64) -> Self {
        #[cfg(rind_backend = "x86_64")]
        if let Some(rsaz) = Self::rsaz(e, n)
            && let Some(r) = self.mod_exp_rsaz(rsaz, e, n, n_montifier, n_0)
        {
            return r;
        }

        let one_mont = n.fixed_one().mont_mul(n_montifier, n, n_0);
        let self_mont = self.to_montgomery(n_montifier, n);

        self_mont.mont_exp(one_mont, e, n, n_0).from_montgomery(n)
    }

    /// aws-lc's RSAZ, where it is the fastest for a 16-word `n` and an `e`
    /// no wider: on x86_64 CPUs with AVX2 but without ADX.
    #[cfg(rind_backend = "x86_64")]
    fn rsaz(e: &Self, n: &Self) -> Option<low::Rsaz> {
        let rsaz = low::Rsaz::check()?;
        if n.used != 16 || e.used > 16 {
            return None;
        }
        Some(rsaz)
    }

    /// [`Self::mod_exp`] by aws-lc's RSAZ, for a 16-word `n` and an `e` no
    /// wider. RSAZ takes every 1024 bits of `e`, so the trace depends on none
    /// of the values.
    #[cfg(rind_backend = "x86_64")]
    fn mod_exp_rsaz(
        &self,
        rsaz: low::Rsaz,
        e: &Self,
        n: &Self,
        n_montifier: &Self,
        n_0: u64,
    ) -> Option<Self> {
        // Each word above `used` is zero.
        let mut r = Self::zero();
        r.used = n.used;
        rsaz.mod_exp(
            r.words.first_chunk_mut()?,
            self.words.first_chunk()?,
            e.words.first_chunk()?,
            n.words.first_chunk()?,
            n_montifier.words.first_chunk()?,
            n_0,
        );
        Some(r)
    }

    /// Computes `self` ^ `e` mod `n`.
    ///
    /// `self` is in the montgomery domain, and so is the result.
    ///
    /// `one_mont` is the identity in the montgomery domain.
    /// `n_0` is `n.mont_neg_inverse()`.
    ///
    /// This is done in a side-channel-free way, with respect to the values of `self`, `e`,
    /// `n` and `n_0`.  The instruction trace depends only on `e.used` and `n.used`.
    #[cfg(rind_backend = "x86_64")]
    pub(crate) fn mont_exp(&self, one_mont: Self, e: &Self, n: &Self, n_0: u64) -> Self {
        let mut r = Self::zero();
        r.used = n.used;
        low::mont_exp(
            r.as_mut_words(),
            self.as_words_with_len_of(n),
            one_mont.as_words_with_len_of(n),
            e.as_words(),
            n.as_words(),
            n_0,
        );
        r
    }

    /// Computes `self` ^ `e` mod `n`, as the x86_64 `mont_exp` does, by a
    /// 5-bit window over `mont_mul` and `mont_sqr`.
    #[cfg(not(rind_backend = "x86_64"))]
    #[expect(
        clippy::indexing_slicing,
        clippy::arithmetic_side_effects,
        reason = "e.used <= N words fit in memory, so 64 * e.used does not overflow; table holds 32 rows of k words, and rows i < 32, i / 2, i - 1 for i >= 2, and 1 lie within it; lsb, a multiple of WINDOW at most top, stays at least WINDOW while positive"
    )]
    pub(crate) fn mont_exp(&self, one_mont: Self, e: &Self, n: &Self, n_0: u64) -> Self {
        const WINDOW: usize = 5;
        let k = n.used;
        let Some(top) = (e.used * 64).checked_sub(1) else {
            return one_mont;
        };

        // `table` holds `self^i` at row `i`: each even power squares its
        // half, and each odd one multiplies the power below it by `self`.
        let mut table = alloc::vec![0; k << WINDOW];
        table[..k].copy_from_slice(one_mont.as_words_with_len_of(n));
        table[k..2 * k].copy_from_slice(self.as_words_with_len_of(n));
        for i in 2..1 << WINDOW {
            let (done, rest) = table.split_at_mut(i * k);
            let row = |j: usize| &done[j * k..(j + 1) * k];
            match i % 2 {
                0 => low::mont_sqr(&mut rest[..k], row(i / 2), n.as_words(), n_0),
                _ => low::mont_mul(&mut rest[..k], row(i - 1), row(1), n.as_words(), n_0),
            }
        }
        // Reads every row, so the trace is the same whichever it takes.
        let select = |z: &mut Self, i: u64| {
            low::bignum_copy_row_from_table(z.as_mut_words(), &table, 1 << WINDOW, k as u64, i)
        };

        // Each product goes to the other of these, then they swap roles.
        let mut term = Self::zero();
        term.used = k;
        let (mut a, mut b) = (term.clone(), term.clone());
        let (mut accum, mut spare) = (&mut a, &mut b);

        // The top window takes what is left above whole windows, starting
        // `accum` at its power rather than squaring `one_mont`.
        let mut lsb = top - top % WINDOW;
        select(accum, window_bits(e.as_words(), lsb, top + 1 - lsb));
        while lsb > 0 {
            lsb -= WINDOW;
            for _ in 0..WINDOW {
                accum.mont_sqr_into(spare, n, n_0);
                core::mem::swap(&mut accum, &mut spare);
            }
            select(&mut term, window_bits(e.as_words(), lsb, WINDOW));
            accum.mont_mul_into(&term, spare, n, n_0);
            core::mem::swap(&mut accum, &mut spare);
        }

        // The powers of a secret base, on the heap.
        low::zeroise(&mut table);
        accum.clone()
    }

    /// Computes the multiplicative inverse of `self` mod `n`.
    ///
    /// For that, `self` and `n` must be coprime: check with `is_coprime()`
    /// first.
    #[must_use]
    #[expect(
        clippy::indexing_slicing,
        clippy::arithmetic_side_effects,
        reason = "N <= MAX_SCRATCH_WORDS, asserted at compile time, so 3 * N fits temp"
    )]
    pub(crate) fn mod_inverse(&self, n: &Self) -> Self {
        let mut r = Self::zero();
        r.used = n.used;
        const { assert!(N <= MAX_SCRATCH_WORDS) };
        // On the stack, as `is_coprime`'s.
        let mut temp = [0u64; 3 * MAX_SCRATCH_WORDS];
        low::bignum_modinv(
            r.as_mut_words(),
            self.as_words_with_len_of(n),
            n.as_words(),
            &mut temp[..N * 3],
        );
        r
    }

    /// Computes `self` mod `m`, where `m` may be even but its top word is
    /// nonzero, in time that depends on the widths and `m`'s length in bits,
    /// which this reveals, but on no value.
    ///
    /// Use `reduce()` if `m` is odd; it will be faster.
    #[must_use]
    // Indexes, and shifts word pairs as `u128`s, rather than calling
    // closures, which Aeneas cannot translate, so `proofs/` can prove RSA's
    // key loading.
    #[expect(
        clippy::indexing_slicing,
        clippy::arithmetic_side_effects,
        reason = "k = m.used <= M and k >= 1 past the early return, so k - 1, i < k, and i - 1 for i > 0 index m, d, and r; wide = used + 1 fits as N words fit in memory, and j - i < wide - i <= k - 1 indexes r; j + 1 < k indexes r"
    )]
    pub(crate) fn reduce_even<const M: usize>(&self, m: &PosInt<M>) -> PosInt<M> {
        assert!(M < N);

        let k = m.used;
        let mut r = PosInt::<M>::zero();
        r.used = k;
        if k == 0 {
            return r;
        }

        // Knuth's algorithm D divides by `m` shifted so its top bit is set,
        // and `self` shifted alike, then shifts the remainder back. RSA
        // reveals its primes' lengths, and so `m`'s.
        // The portable backend's targets may count leading zeros with
        // branches, as riscv64 without Zbb and 32-bit PowerPC do, so it takes
        // the bit length from `bignum_bitsize`, which branches on nothing.
        // A word's length is at most 64, but the subtraction wraps anyway,
        // since a debug build's overflow check would branch on it before it
        // is public.
        #[cfg(not(rind_backend = "portable"))]
        let zeros = m.words[k - 1].leading_zeros();
        #[cfg(rind_backend = "portable")]
        let zeros = 64u32.wrapping_sub(low::bignum_bitsize(&m.words[k - 1..k]) as u32);
        let shift = low::ct::into_public(zeros);
        let mut d = PosInt::<M>::zero();
        d.used = k;
        for i in 0..k {
            let below = if i > 0 { m.words[i - 1] } else { 0 };
            let pair = (u128::from(m.words[i]) << 64) | u128::from(below);
            d.words[i] = ((pair << shift) >> 64) as u64;
        }
        let v = low::word_recip(d.words[k - 1]);

        // The shifted `self` is a word wider. Any k - 1 of its words are
        // below `d`, so its top ones start the remainder, and each step
        // brings in the next word down.
        let wide = self.used + 1;
        let i = wide.saturating_sub(k - 1);
        for j in i..wide {
            r.words[j - i] = shifted_word(self.as_words(), j, shift);
        }
        for j in (0..i).rev() {
            shift_in_word_mod(
                r.as_mut_words(),
                shifted_word(self.as_words(), j, shift),
                d.as_words(),
                v,
            );
        }

        for j in 0..k {
            let above = if j + 1 < k { r.words[j + 1] } else { 0 };
            let pair = (u128::from(above) << 64) | u128::from(r.words[j]);
            r.words[j] = (pair >> shift) as u64;
        }
        r
    }

    /// Computes `self` + `b`
    #[must_use]
    pub(crate) fn add(&self, b: &Self) -> Self {
        let mut r = Self::zero();
        low::bignum_add(&mut r.words, self.as_words(), b.as_words());
        r.used = low::bignum_digitsize(&r.words);
        r
    }

    /// Computes `self` - `b`
    #[must_use]
    pub(crate) fn sub(&self, b: &Self) -> Self {
        let mut r = Self::zero();
        r.used = self.used;
        // TODO: could pull in bignum_sub for this.
        low::bignum_optsub(
            r.as_mut_words(),
            self.as_words(),
            b.as_words_with_len_of(self),
            1,
        );
        r
    }

    /// Computes `self` - `b` mod `p`
    #[must_use]
    pub(crate) fn sub_mod(&self, b: &Self, p: &Self) -> Self {
        let mut r = Self::zero();
        r.used = p.used;
        low::bignum_modsub(
            r.as_mut_words(),
            self.as_words(),
            b.as_words(),
            p.as_words(),
        );
        r
    }

    /// Zero extends `self` to have a larger representation.
    #[must_use]
    pub(crate) fn widen<const M: usize>(&self) -> PosInt<M> {
        assert!(M >= N);
        let mut r = PosInt::<M>::zero();
        r.words[..self.used].copy_from_slice(self.as_words());
        r.used = self.used;
        r
    }
}

// All-zero bytes are a valid zero.
impl<const N: usize> low::Zeroable for PosInt<N> {}

/// The widest operands of `is_coprime` and `mod_inverse`, an 8192-bit
/// modulus, whose scratch is sized for it on the stack.
const MAX_SCRATCH_WORDS: usize = 128;

/// `base` ^ `e` mod `n`, one of a pair for [`PosInt::mod_exp_pair`], where
/// `n_montifier` is `n.montifier()` and `n_0` is `n.mont_neg_inverse()`.
pub(crate) struct ModExp<'a, const N: usize> {
    pub(crate) base: &'a PosInt<N>,
    pub(crate) e: &'a PosInt<N>,
    pub(crate) n: &'a PosInt<N>,
    pub(crate) n_montifier: &'a PosInt<N>,
    pub(crate) n_0: u64,
}

/// A `SecretPosInt` is a `PosInt` containing long-term key material.
///
/// It is zeroed on drop.
pub(crate) struct SecretPosInt<const N: usize>(PosInt<N>);

impl<const N: usize> From<PosInt<N>> for SecretPosInt<N> {
    fn from(pi: PosInt<N>) -> Self {
        Self(PosInt {
            used: pi.used,
            words: low::ct::into_secret(pi.words),
        })
    }
}

impl<const N: usize> Deref for SecretPosInt<N> {
    type Target = PosInt<N>;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl<const N: usize> DerefMut for SecretPosInt<N> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

impl<const N: usize> Drop for SecretPosInt<N> {
    fn drop(&mut self) {
        // The whole value, as 32-bit targets pad after `used`.
        low::zeroise_value(&mut self.0);
    }
}

/// The `width` bits of `e` from bit `lsb` up, which must lie within it. Only
/// the positions decide which words are read, so the bits may be secret.
#[cfg(not(rind_backend = "x86_64"))]
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "callers keep lsb + width <= 64 * e.len() with 1 <= width <= 5, so word < e.len(), word + 1 < e.len() when the window crosses a word, and shift < 64"
)]
fn window_bits(e: &[u64], lsb: usize, width: usize) -> u64 {
    let (word, shift) = (lsb / 64, lsb % 64);
    let mut bits = e[word] >> shift;
    if shift + width > 64 {
        bits |= e[word + 1] << (64 - shift);
    }
    bits & ((1 << width) - 1)
}

#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "start < bytes.len() before each step, so start <= bytes.len()"
)]
/// `bytes` without its leading zero bytes.
pub(crate) fn trim_leading_zeroes(bytes: &[u8]) -> &[u8] {
    let mut start = 0;
    while start < bytes.len() && bytes[start] == 0x00 {
        start += 1;
    }
    &bytes[start..]
}

/// The word `i` from the top of `x`, or zero if it is not that wide.
#[expect(
    clippy::indexing_slicing,
    reason = "callers pass i >= 1, so j = x.len() - i < x.len()"
)]
fn word_below(x: &[u64], i: usize) -> u64 {
    match x.len().checked_sub(i) {
        Some(j) => x[j],
        None => 0,
    }
}

/// Replaces `u` with `u * 2^64 mod d`, in variable time.
///
/// This is one step of Knuth's algorithm D (TAOCP 4.3.1). `d`'s top bit must
/// be set, `u` must be below `d`, and both must be as wide.
// Out of line, so `admin/ct-vartime`'s list of public divisions names this
// function rather than its callers.
#[inline(never)]
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "k = d.len() >= 1 past the early return and u is as wide, so k - 1, i - 1 for i >= 1, and i < k index both; d's top bit is set, so d1 > 0; q < 2^64, so q * d1 <= num and q * d[i] + carry < 2^128; the refinement runs only while rem < 2^64 and q * d0 > 0"
)]
fn mul_word_mod(u: &mut [u64], d: &[u64]) {
    // Indexes rather than zipping or calling closures, which Aeneas cannot
    // translate, so `proofs/` can prove RSA's key loading.
    let k = d.len();
    if k == 0 {
        return;
    }
    let (d1, d0) = (d[k - 1], word_below(d, 2));
    let (u2, u1, u0) = (word_below(u, 1), word_below(u, 2), word_below(u, 3));
    for j in 1..k {
        let i = k - j;
        u[i] = u[i - 1];
    }
    u[0] = 0;

    // Estimate the quotient word from the top words, then refine it with
    // the next, after which it is at most one too large. `u` is below `d`,
    // so u2 <= d1.
    let num = (u128::from(u2) << 64) | u128::from(u1);
    let mut q = if u2 < d1 {
        num / u128::from(d1)
    } else {
        u128::from(u64::MAX)
    };
    let mut rem = num - q * u128::from(d1);
    while rem >> 64 == 0 && q * u128::from(d0) > ((rem << 64) | u128::from(u0)) {
        q -= 1;
        rem += u128::from(d1);
    }

    // (u2, u) -= q * d, then add d back if that went negative.
    let mut carry = 0u64;
    let mut borrow = false;
    for i in 0..k {
        let product = q * u128::from(d[i]) + u128::from(carry);
        carry = (product >> 64) as u64;
        let (diff, b1) = u[i].overflowing_sub(product as u64);
        let (diff, b2) = diff.overflowing_sub(u64::from(borrow));
        u[i] = diff;
        borrow = b1 | b2;
    }
    if u2 < carry || (u2 == carry && borrow) {
        let mut carry = false;
        for i in 0..k {
            let (sum, c1) = u[i].overflowing_add(d[i]);
            let (sum, c2) = sum.overflowing_add(u64::from(carry));
            u[i] = sum;
            carry = c1 | c2;
        }
    }
}

/// Word `i` of `x` shifted up by `shift` bits, for `shift` below 64, or of
/// zero beyond its length: the shifted value is a word wider.
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "x[i] is read only for i < x.len(), and x[i - 1] only for 1 <= i <= x.len()"
)]
fn shifted_word(x: &[u64], i: usize, shift: u32) -> u64 {
    let word = if i < x.len() { x[i] } else { 0 };
    let below = if i > 0 && i <= x.len() { x[i - 1] } else { 0 };
    let pair = (u128::from(word) << 64) | u128::from(below);
    ((pair << shift) >> 64) as u64
}

/// Replaces `u` with `(u * 2^64 + w) mod d`, in constant time, given `v`,
/// `word_recip` of `d`'s top word.
///
/// This is one step of Knuth's algorithm D (TAOCP 4.3.1), as
/// `mul_word_mod`, but estimating each quotient word by multiplying by `v`,
/// the reciprocal Möller and Granlund divide by ("Improved division by
/// invariant integers", 2011), and correcting it by masks rather than
/// branches. `d`'s top bit must be set, `u` must be below `d`, and both
/// must be as wide. Values wrap, though the bounds rule out overflow, since
/// a debug build's overflow check would branch on them.
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "k = d.len() >= 1 past the early return and u is as wide, so k - 1, i - 1 for i >= 1, and i < k index both"
)]
fn shift_in_word_mod(u: &mut [u64], w: u64, d: &[u64], v: u64) {
    // Indexes and fixed-count loops rather than zipping or calling
    // closures, which Aeneas cannot translate, so `proofs/` can prove RSA's
    // key loading.
    let k = d.len();
    if k == 0 {
        return;
    }
    let (d1, d0) = (d[k - 1], word_below(d, 2));
    let u2 = word_below(u, 1);
    for j in 1..k {
        let i = k - j;
        u[i] = u[i - 1];
    }
    u[0] = w;
    let (u1, u0) = (word_below(u, 1), word_below(u, 2));

    // (2^64 + v) * u2 / 2^64 is at most three below the quotient of (u2, u1)
    // by d1, and below 2^64 as u2 <= d1. Each step adds one while the
    // remainder is at least d1, stopping at 2^64 - 1 as Knuth's estimate
    // does when u2 = d1.
    let num = (u128::from(u2) << 64) | u128::from(u1);
    let mut q = u2.wrapping_add((u128::from(u2).wrapping_mul(u128::from(v)) >> 64) as u64);
    let mut rem = num.wrapping_sub(u128::from(q).wrapping_mul(u128::from(d1)));
    for _ in 0..3 {
        let up = (borrow_u128(rem, u128::from(d1)) ^ 1) & nonzero(!q);
        q = q.wrapping_add(up);
        rem = rem.wrapping_sub(u128::from(d1 & mask(up)));
    }

    // That is at most two too large (Knuth's Theorem B). Knuth's step D3
    // tests it against the next words, and one test leaves it at most one
    // too large: a failing one bounds it by the quotient of the top three
    // words by d's top two, and a passing one shows it above that. D3
    // repeats the test only to skip adding back, which this always does.
    let over = borrow_u128(
        (rem << 64) | u128::from(u0),
        u128::from(q).wrapping_mul(u128::from(d0)),
    );
    q = q.wrapping_sub(over & low::ct::is_zero((rem >> 64) as u64));

    // (u2, u) -= q * d, then add d back if that went negative.
    let mut carry = 0u64;
    let mut borrow = 0u64;
    for i in 0..k {
        let product = u128::from(q)
            .wrapping_mul(u128::from(d[i]))
            .wrapping_add(u128::from(carry));
        carry = (product >> 64) as u64;
        let (diff, b) = sub_borrow(u[i], product as u64, borrow);
        u[i] = diff;
        borrow = b;
    }
    let (_, negative) = sub_borrow(u2, carry, borrow);
    let keep = mask(negative);
    let mut carry = 0u64;
    for i in 0..k {
        let (sum, c) = add_carry(u[i], d[i] & keep, carry);
        u[i] = sum;
        carry = c;
    }
}

/// One if `x` is nonzero, zero if not, hidden so the compiler cannot read it
/// as a comparison.
fn nonzero(x: u64) -> u64 {
    low::ct::opaque((x | low::ct::opaque(x.wrapping_neg())) >> 63)
}

/// All ones for one and zero for zero, hidden so the compiler cannot turn
/// the select it feeds into a branch.
fn mask(bit: u64) -> u64 {
    low::ct::opaque(0u64.wrapping_sub(bit))
}

/// 1 if `x < y`, else 0, hidden, as the borrow of a two-word subtraction:
/// a `u128` comparison spans two registers, which LLVM lowers with a branch
/// where the CPU has no conditional move, as on riscv64, s390x, and
/// powerpc64.
fn borrow_u128(x: u128, y: u128) -> u64 {
    let (_, borrow) = sub_borrow(x as u64, y as u64, 0);
    let (_, borrow) = sub_borrow((x >> 64) as u64, (y >> 64) as u64, borrow);
    borrow
}

/// `x - y - borrow`, where `borrow` is 0 or 1, and its borrow out, 0 or 1,
/// hidden. A 64-bit target takes it from `overflowing_sub`'s flags, hidden
/// at each step, since LLVM can rebuild a chain of flags as a comparison and
/// branch on it where the CPU has no conditional move. A 32-bit one takes
/// it from the top bits of the operands and the difference (Hacker's Delight
/// 2-13): there a flag is a comparison across registers, which 32-bit
/// PowerPC branches on.
#[cfg(target_pointer_width = "64")]
fn sub_borrow(x: u64, y: u64, borrow: u64) -> (u64, u64) {
    let (diff, b1) = x.overflowing_sub(y);
    let (diff, b2) = diff.overflowing_sub(borrow);
    (diff, low::ct::opaque(u64::from(b1 | b2)))
}

/// `x - y - borrow`, where `borrow` is 0 or 1, and its borrow out, hidden.
#[cfg(not(target_pointer_width = "64"))]
fn sub_borrow(x: u64, y: u64, borrow: u64) -> (u64, u64) {
    let diff = x.wrapping_sub(y).wrapping_sub(borrow);
    (diff, low::ct::opaque(((!x & y) | (!(x ^ y) & diff)) >> 63))
}

/// `x + y + carry`, where `carry` is 0 or 1, and its carry out, 0 or 1, as
/// `sub_borrow` takes its borrow.
#[cfg(target_pointer_width = "64")]
fn add_carry(x: u64, y: u64, carry: u64) -> (u64, u64) {
    let (sum, c1) = x.overflowing_add(y);
    let (sum, c2) = sum.overflowing_add(carry);
    (sum, low::ct::opaque(u64::from(c1 | c2)))
}

/// `x + y + carry`, where `carry` is 0 or 1, and its carry out, hidden.
#[cfg(not(target_pointer_width = "64"))]
fn add_carry(x: u64, y: u64, carry: u64) -> (u64, u64) {
    let sum = x.wrapping_add(y).wrapping_add(carry);
    (sum, low::ct::opaque(((x & y) | ((x | y) & !sum)) >> 63))
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use num_bigint::BigUint;
    use proptest::prelude::*;

    use super::*;
    use crate::test::bignum::{div_r, mod_exp_vectors, mod_mul_vectors};

    // Through the products and exponentiation this CPU picks, on every
    // backend; the backends' own tests run each of their routines.
    #[test]
    fn aws_lc_mod_mul() {
        for v in mod_mul_vectors() {
            let int = |words: &[u64]| PosInt::<64>::from_words(words).unwrap();
            let n = int(&v.m);
            let got = int(&v.a).mont_mul(&int(&v.b), &n, n.mont_neg_inverse());
            assert_eq!(got.as_words(), div_r(&v.want, &v.m), "{}", v.at);
        }
    }

    #[test]
    fn aws_lc_mod_exp() {
        for v in mod_exp_vectors() {
            let int = |words: &[u64]| PosInt::<128>::from_words(words).unwrap();
            let n = int(&v.m);
            let got = int(&v.a).mod_exp(&int(&v.e), &n, &n.montifier(), n.mont_neg_inverse());
            assert_eq!(got.as_words(), v.want, "{}", v.at);
        }
    }

    /// Against the constant-time montifier, at the extremes of each width,
    /// including a top word of one.
    #[test]
    fn pub_montifier() {
        for bits in [1024usize, 1025, 2047, 2048, 2049, 3072, 4095, 8192] {
            let len = bits.div_ceil(64);
            let mut low = PosInt::<128>::zero();
            low.used = len;
            low.words[0] = 1;
            low.words[(bits - 1) / 64] |= 1 << ((bits - 1) % 64);
            let mut high = PosInt::<128>::zero();
            high.used = len;
            high.words[..len].fill(u64::MAX);
            high.words[len - 1] >>= 64 * len - bits;

            for n in [low, high] {
                assert!(n.pub_montifier().pub_equals(&n.montifier()), "{bits} bits");
            }
        }
    }

    /// Against square-and-multiply, at each width class aarch64's
    /// `bn_mul_mont` branches on, and exponents of one to five words, whose
    /// top windows take each width from one to five bits.
    #[cfg(not(rind_backend = "x86_64"))]
    #[test]
    fn mont_exp_matches_square_and_multiply() {
        let mut state = 0x6a09_e667_f3bc_c908u64;
        let mut word = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        for k in [1, 2, 7, 8, 16, 17] {
            let mut n = PosInt::<32>::zero();
            n.used = k;
            n.words[..k].fill_with(&mut word);
            n.words[0] |= 1;
            n.words[k - 1] |= 1 << 63;
            let n_0 = n.mont_neg_inverse();
            let montifier = n.montifier();
            let one_mont = n.fixed_one().to_montgomery(&montifier, &n);

            // A base below `n`, with its extremes, zero and `n - 1`, and an
            // exponent of zero, of every bit set, and random.
            for case in 0..5 {
                let mut x = PosInt::<32>::zero();
                x.used = k;
                x.words[..k].fill_with(&mut word);
                x.words[k - 1] >>= 1;
                match case {
                    0 => x.words[..k].fill(0),
                    1 => {
                        x.words[..k].copy_from_slice(n.as_words());
                        x.words[0] -= 1;
                    }
                    _ => {}
                }
                let x = x.to_montgomery(&montifier, &n);

                for len in 1..=5 {
                    let mut e = PosInt::<32>::zero();
                    e.used = len;
                    match case {
                        2 => {}
                        3 => e.words[..len].fill(u64::MAX),
                        _ => e.words[..len].fill_with(&mut word),
                    }

                    let mut want = one_mont.clone();
                    for i in (0..len * 64).rev() {
                        want = want.mont_sqr(&n, n_0);
                        if e.words[i / 64] >> (i % 64) & 1 == 1 {
                            want = want.mont_mul(&x, &n, n_0);
                        }
                    }
                    let got = x.mont_exp(one_mont.clone(), &e, &n, n_0);
                    assert_eq!(
                        got.equals(&want),
                        1,
                        "{k} words, case {case}, {len}-word exponent"
                    );
                }
            }
        }
    }

    /// Dual RSAZ takes a pair of 16-word moduli wherever the CPU runs it, and
    /// leaves moduli of different widths, or an exponent wider than them, to
    /// the exponentiations one at a time.
    #[cfg(rind_backend = "x86_64")]
    #[test]
    fn mod_exp_pair_rsaz_takes_what_fits() {
        let mut state = 0x3c6e_f372_fe94_f82bu64;
        let mut random = |k: usize| {
            let mut x = PosInt::<32>::zero();
            x.used = k;
            for w in &mut x.words[..k] {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                *w = state;
            }
            x
        };
        let mut odd = |k: usize| {
            let mut n = random(k);
            n.words[0] |= 1;
            n.words[k - 1] |= 1 << 63;
            n
        };
        let moduli = [odd(24), odd(24), odd(23)];
        let montifiers = moduli.each_ref().map(PosInt::montifier);
        // Each below every modulus, as a 23-word value is.
        let base = random(23);
        // Exponents of 24 and 25 words.
        let exponents = [random(24), random(25)];
        let operands = |i: usize, e: usize| ModExp {
            base: &base,
            e: &exponents[e],
            n: &moduli[i],
            n_montifier: &montifiers[i],
            n_0: moduli[i].mont_neg_inverse(),
        };
        let takes = |[i, j]: [usize; 2], [ei, ej]: [usize; 2]| {
            PosInt::rsaz_pair(&operands(i, ei), &operands(j, ej)).is_some()
        };

        assert_eq!(takes([0, 1], [0, 0]), low::RsazAvx512::check(24).is_some());
        assert!(!takes([0, 2], [0, 0]));
        assert!(!takes([0, 1], [0, 1]));
    }

    /// A word of the kind a carry or a quotient estimate goes wrong on:
    /// random, or zero, one, all ones, the top bit alone, or all but it.
    fn edge_word() -> impl Strategy<Value = u64> {
        prop_oneof![
            4 => any::<u64>(),
            1 => Just(0),
            1 => Just(1),
            1 => Just(u64::MAX),
            1 => Just(1 << 63),
            1 => Just((1 << 63) - 1),
        ]
    }

    fn big(words: &[u64]) -> BigUint {
        BigUint::from_slice(
            &words
                .iter()
                .flat_map(|w| [*w as u32, (w >> 32) as u32])
                .collect::<Vec<_>>(),
        )
    }

    /// `x`'s value in `k` words.
    fn words_of(x: &BigUint, k: usize) -> Vec<u64> {
        let mut words = x.to_u64_digits();
        words.resize(k, 0);
        words
    }

    /// `word_recip` is `floor((2^128 - 1) / a) - 2^64` for every `a` with
    /// its top bit set: Möller and Granlund's reciprocal.
    #[test]
    fn word_recip() {
        let mut state = 0x243f_6a88_85a3_08d3u64;
        let edges = [
            1 << 63,
            (1 << 63) + 1,
            u64::MAX,
            u64::MAX - 1,
            0xc000_0000_0000_0000,
        ];
        for a in edges.into_iter().chain(
            core::iter::repeat_with(|| {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                state | 1 << 63
            })
            .take(10_000),
        ) {
            let want = (u128::MAX / u128::from(a) - (1 << 64)) as u64;
            assert_eq!(low::word_recip(a), want, "{a:#x}");
        }
    }

    /// The paths random words almost never take, each found by searching a
    /// model of the step: `mul_word_mod`'s, at `w` = 0, then each of the
    /// estimate's corrections at its most.
    #[test]
    fn shift_in_word_mod_paths() {
        const TOP: u64 = 1 << 63;
        const MAX: u64 = u64::MAX;
        for (u, w, d, want, why) in [
            (
                vec![0, 0, 1],
                0,
                vec![1, 0, TOP],
                vec![MAX, MAX, TOP - 1],
                "added back",
            ),
            (
                vec![0, 0, 1],
                0,
                vec![0, MAX, TOP],
                vec![0, 1, TOP - 1],
                "refined",
            ),
            (
                vec![0, MAX, 0],
                0,
                vec![1, 0, MAX],
                vec![0, 0, MAX],
                "carried back",
            ),
            (
                vec![0xf3be_f760_2099_4439, 0x895d_6d4d_597a_8140],
                0x827f_9413_51a8_0fcb,
                vec![1, 0x895d_6d4d_597a_8142],
                vec![0x827f_9413_51a8_0fcd, 0x0679_d1fa_d38e_46bc],
                "three corrections up",
            ),
            (
                vec![0x02ee_6202_733b_acfd, 0x97ee_97f3_c9b1_dfe2],
                MAX,
                vec![0xd942_e327_880e_d9cf, 0x97ee_97f3_c9b1_dfe3],
                vec![0x650b_8c9e_203b_673b, 0x8965_deaa_11f4_52be],
                "refined, then added back",
            ),
            (
                vec![
                    0x80e5_caa1_ad91_4adc,
                    0x0da3_bc5a_9882_b3dc,
                    0x8702_66c4_4155_d7ef,
                ],
                0x6bc1_5385_57e5_4acc,
                vec![0, 0x2adf_559a_11cb_c288, 0x8702_66c4_4155_d7ef],
                vec![
                    0x6bc1_5385_57e5_4acc,
                    0xabc5_203b_bf5d_0d64,
                    0x69c6_cd84_c80c_c943,
                ],
                "capped at u2 = d1",
            ),
            (
                vec![
                    0x713a_7600_51b4_3f2f,
                    0x38e3_a30e_bf56_7f42,
                    0xa86b_ef29_8999_18a7,
                ],
                MAX,
                vec![0xb089_4f5a_fca7_cb5f, MAX, 0xa86b_ef29_8999_18a7],
                vec![
                    0x6112_9eb5_f94f_96bd,
                    0xc0b1_26a5_550c_73d0,
                    0x89bb_8161_d288_b092,
                ],
                "capped, then refined",
            ),
        ] {
            let mut u = u;
            super::shift_in_word_mod(&mut u, w, &d, low::word_recip(d[d.len() - 1]));
            assert_eq!(u, want, "{why}");
        }
    }

    proptest! {
        /// One step, against `num-bigint`, with `u`'s top word at `d`'s,
        /// where the estimate stops at 2^64 - 1, as often as not.
        #[test]
        fn shift_in_word_mod(
            d in prop::collection::vec(edge_word(), 1..=6),
            u in prop::collection::vec(edge_word(), 6),
            w in edge_word(),
            top in any::<bool>(),
        ) {
            let k = d.len();
            let mut d = d;
            d[k - 1] |= 1 << 63;
            let mut u = words_of(&(big(&u[..k]) % big(&d)), k);
            if top {
                // d - 1 - (u mod 2^(64(k - 1))): below d, with d's top word.
                let low = big(&u[..k - 1]);
                u = words_of(&(big(&d) - 1u32 - low), k);
            }
            let want = (big(&u) << 64u32 | BigUint::from(w)) % big(&d);
            let v = low::word_recip(d[k - 1]);
            super::shift_in_word_mod(&mut u, w, &d, v);
            prop_assert_eq!(u, words_of(&want, k));
        }

        /// Against `num-bigint`, for moduli of every shift from their top
        /// word, and values narrower than them as well as wider.
        #[test]
        fn reduce_even(
            m in prop::collection::vec(edge_word(), 1..=8),
            x in prop::collection::vec(edge_word(), 0..=20),
        ) {
            let mut m = m;
            let k = m.len();
            if m[k - 1] == 0 {
                m[k - 1] = 1;
            }
            let (mm, xx) = (PosInt::<8>::from_words(&m).unwrap(), PosInt::<20>::from_words(&x).unwrap());
            let got = xx.reduce_even(&mm);
            prop_assert_eq!(got.as_words(), words_of(&(big(&x) % big(&m)), k));
        }
    }

    /// The rare quotient estimates `pub_montifier`'s moduli never reach.
    #[test]
    fn mul_word_mod() {
        const TOP: u64 = 1 << 63;
        for (mut u, d, want, why) in [
            // 2^192 mod 2^191 + 1: the estimate 2 survives refinement, so
            // the remainder goes negative and d is added back.
            (
                [0, 0, 1],
                [1, 0, TOP],
                [u64::MAX, u64::MAX, TOP - 1],
                "added back",
            ),
            // 2^192 mod 2^191 + 2^128 - 2^64: the second word refines the
            // estimate 2 down to 1.
            ([0, 0, 1], [0, u64::MAX, TOP], [0, 1, TOP - 1], "refined"),
            // Adding d back carries between words.
            (
                [0, u64::MAX, 0],
                [1, 0, u64::MAX],
                [0, 0, u64::MAX],
                "carried back",
            ),
        ] {
            super::mul_word_mod(&mut u, &d);
            assert_eq!(u, want, "{why}");
        }
    }

    /// `from_secret_bytes` reads the value `from_bytes` does, as wide as its
    /// input, and `fit` narrows it to any width it fits in. Under
    /// `admin/ctgrind` neither branches on the bytes.
    #[test]
    fn from_secret_bytes_and_fit() {
        for len in 0..=19 {
            for zeroes in 0..=len {
                let mut bytes = vec![0u8; len];
                for (i, b) in bytes.iter_mut().enumerate().skip(zeroes) {
                    // Nonzero first, then zero every third byte.
                    *b = if i == zeroes {
                        0x80
                    } else {
                        (i % 3) as u8 * 0x55
                    };
                }
                let want = PosInt::<2>::from_bytes(&bytes);
                low::ct::secret_slice(&mut bytes);
                let got = PosInt::<2>::from_secret_bytes(&bytes);
                let (want, mut got) = match (want, got) {
                    (Ok(want), Ok(got)) => (want, got),
                    (want, got) => {
                        // Only a nonzero byte above two words is refused.
                        assert!(len > 16, "{len} bytes, {zeroes} leading zeroes");
                        assert_eq!(want.is_err(), zeroes < len - 16);
                        assert_eq!(got.is_err(), zeroes < len - 16);
                        continue;
                    }
                };
                assert_eq!(got.used, len.min(16).div_ceil(8));
                for words in 0..=2 {
                    let mut fitted = got.clone();
                    let fits = low::ct::into_public(fitted.fit(words)) == 1;
                    assert_eq!(fits, want.used <= words, "{len} bytes, {zeroes} zeroes");
                    assert_eq!(fitted.used, words);
                    if fits {
                        assert!(low::ct::into_public(fitted).pub_equals(&want));
                    }
                }
                assert_eq!(low::ct::into_public(got.fit(2)), 1);
                assert!(low::ct::into_public(got).pub_equals(&want));
            }
        }
    }

    #[test]
    fn from_bytes() {
        // no bytes -> zero
        assert!(
            PosInt::<1>::from_bytes(&[])
                .unwrap()
                .pub_equals(&PosInt::<1>::zero())
        );

        // from single zero byte
        assert!(
            PosInt::<1>::from_bytes(&[0])
                .unwrap()
                .pub_equals(&PosInt::<1>::zero())
        );

        // can parse exactly 8N bytes
        assert!(
            PosInt::<1>::from_bytes(&[0; 8])
                .unwrap()
                .pub_equals(&PosInt::<1>::zero())
        );

        // cannot parse > 8N bytes (excluding leading zeroes)
        assert_eq!(
            PosInt::<1>::from_bytes(&[1; 9]).unwrap_err(),
            Error::WrongLength
        );
        PosInt::<1>::from_bytes(&[0; 9]).unwrap();

        // can parse both entire words and remaining bytes
        assert_eq!(
            PosInt::<2>::from_bytes(&[1, 0, 0, 0, 0, 0, 0, 0, 2])
                .unwrap()
                .as_words(),
            &[2, 1]
        );

        // and remaining bytes that require combining
        assert_eq!(
            PosInt::<1>::from_bytes(&[0x11, 0x22, 0x33, 0x44])
                .unwrap()
                .as_words(),
            &[0x11223344]
        );

        // multi-word PosInt with leading zeros
        let p = PosInt::<2>::from_bytes(&[0x00, 0x00, 0x00, 0x00, 0x00, 0x11, 0x22, 0x33, 0x44])
            .unwrap();
        let mut expected = PosInt::<2>::zero();
        assert!(expected.push_word(0x11223344).is_ok());
        assert!(p.pub_equals(&expected));
        assert!(expected.push_word(0).is_ok());
        assert!(p.pub_equals(&expected));
    }

    #[test]
    fn to_bytes() {
        let mut buf = [0xff; 8];
        assert!(PosInt::<2>::zero().to_bytes(&mut buf).unwrap().is_empty());

        let all_bits_set = PosInt::<2>::from_bytes(&[0xff; 16]).unwrap();
        assert_eq!(
            all_bits_set.to_bytes(&mut buf).unwrap_err(),
            Error::WrongLength
        );
        assert_eq!(
            all_bits_set.to_bytes_asn1(&mut buf).unwrap_err(),
            Error::WrongLength
        );

        let mut buf16 = [0; 16];
        all_bits_set.to_bytes(&mut buf16).unwrap();
        assert_eq!(buf16, [0xff; 16]);
        let mut buf_asn1 = [0; 17];
        all_bits_set.to_bytes_asn1(&mut buf_asn1).unwrap();
        assert_eq!(
            buf_asn1,
            [
                0x00, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
                0xff, 0xff, 0xff
            ]
        );
    }

    #[test]
    fn mul() {
        // identities
        let zero_1 = PosInt::<1>::zero();
        let zero_2 = PosInt::<2>::zero();
        let one_1 = PosInt::<1>::one();
        let one_2 = PosInt::<2>::one();

        let r = PosInt::mul(&one_1, &one_1);
        assert!(r.pub_equals(&one_2));

        let r = PosInt::mul(&zero_1, &one_1);
        assert!(r.pub_equals(&zero_2));

        let r = PosInt::mul(&zero_1, &zero_1);
        assert!(r.pub_equals(&zero_2));

        let x_4 = PosInt::<4>::from_bytes(b"\xed\x1f\xde\xb5\xc6\x39\x43\x8f\xea\x1d\x05\x9c\xba\xa8\xd3\x7c\x13\x96\xf4\x96\x1c\x8e\x5f\x52\x8f\x3c\x4c\x3c\x45\xe5\x75\xa2").unwrap();
        let y_4 = PosInt::<4>::from_bytes(b"\x38\x8f\xb5\xd8\xbd\xad\x46\xfd\xe2\x8e\x33\x11\xe4\xdd\xef\x79\x70\xfe\x4a\xb9\xef\x24\x85\xbe\x4f\xde\x81\x79\x36\x0c\x9c\x86").unwrap();
        let xy_8: PosInt<8> = PosInt::mul(&x_4, &y_4);
        println!("{xy_8:x?}");

        let expect_8 = PosInt::<8>::from_bytes(b"\x34\x64\x15\xf5\x75\xf1\xb7\x01\x8b\x1d\xc4\x68\xde\x4b\xf7\x6e\x6f\x62\x87\xa1\x44\x08\x6f\xb1\x85\x9c\xf3\x84\x41\x64\x48\x9d\x16\xe7\xb0\xd0\xd3\x56\x13\xba\xa2\xb9\xa6\x12\x1a\x6c\x2f\x93\xcd\xe4\x20\xfa\x41\xa4\xef\xa2\xab\xcd\x8b\x48\x19\x62\x4a\xcc").unwrap();
        assert!(xy_8.pub_equals(&expect_8));
    }

    #[test]
    fn basics() {
        let zero = PosInt::<1>::zero();
        let one = PosInt::<1>::one();
        let two = PosInt::<1>::word(2);
        let max_one_word = PosInt::<1>::word(u64::MAX);

        assert_eq!(zero.len_bits(), 0);
        assert_eq!(zero.is_even(), 1);
        assert_eq!(zero.equals(&zero), 1);
        assert_eq!(zero.count_trailing_zeroes(), 0);
        assert_eq!(zero.less_than(&one), 1);
        assert_eq!(one.less_than(&zero), 0);

        assert_eq!(one.len_bits(), 1);
        assert_eq!(one.is_even(), 0);
        assert_eq!(one.count_trailing_zeroes(), 0);
        assert_eq!(one.equals(&one), 1);

        assert_eq!(two.len_bits(), 2);
        assert_eq!(two.is_even(), 1);
        assert_eq!(two.count_trailing_zeroes(), 1);
        assert_eq!(two.equals(&two), 1);

        assert_eq!(max_one_word.len_bits(), 64);
        assert_eq!(max_one_word.is_even(), 0);
        assert_eq!(max_one_word.equals(&max_one_word), 1);
        assert_eq!(one.less_than(&max_one_word), 1);

        let two_words = PosInt::<2>::from_bytes(&[0xff; 16]).unwrap();
        assert_eq!(two_words.len_bits(), 128);
        assert_eq!(two_words.is_even(), 0);
        assert_eq!(two_words.equals(&two_words), 1);
        assert_eq!(two_words.fixed_one().less_than(&two_words), 1);

        let mut two_words = PosInt::<2>::zero();
        const LOW_ORDER_WORD: u64 = 0xfedcba9876543210;
        const HIGH_ORDER_WORD: u64 = 0x1234;
        assert!(two_words.push_word(LOW_ORDER_WORD).is_ok());
        assert!(two_words.push_word(HIGH_ORDER_WORD).is_ok());
        assert!(two_words.push_word(0).is_err());
        let mut out = [0; 15];
        assert!(two_words.to_bytes(&mut out).is_err());
        let mut out = [0; 16];
        assert!(two_words.to_bytes(&mut out).is_ok());
        assert_eq!(
            u64::from_be_bytes(out[0..8].try_into().unwrap()),
            HIGH_ORDER_WORD
        );
        assert_eq!(
            u64::from_be_bytes(out[8..16].try_into().unwrap()),
            LOW_ORDER_WORD
        );
    }

    /// A narrower subtrahend's borrow runs through the wider value's words.
    #[test]
    fn sub_narrower() {
        let w = PosInt::<2>::from_words(&[1, 1]).unwrap();
        assert_eq!(w.sub(&PosInt::word(3)).as_words(), &[u64::MAX - 1, 0]);
    }

    #[test]
    fn is_coprime() {
        let (four, six, nine) = (PosInt::<1>::word(4), PosInt::word(6), PosInt::word(9));
        assert_eq!(four.is_coprime(&nine), 1);
        assert_eq!(four.is_coprime(&six), 0);
    }

    // A one-word modulus: algorithm D at k = 1, whose divisor has no second
    // word.
    #[test]
    fn reduce_even_by_a_word() {
        let a =
            PosInt::<3>::from_words(&[0x0123_4567_89ab_cdef, 0xfedc_ba98_7654_3210, 7]).unwrap();
        let m = PosInt::<1>::word(0xffff_ffff_0000_0001);
        let want = ((7u128 << 64 | 0xfedc_ba98_7654_3210) % 0xffff_ffff_0000_0001) << 64
            | 0x0123_4567_89ab_cdef;
        assert_eq!(
            a.reduce_even(&m).as_words(),
            &[(want % 0xffff_ffff_0000_0001) as u64]
        );
    }

    #[test]
    fn test_reduce_even() {
        let mut a = PosInt::<32>::zero();
        for i in 0..32 {
            a.push_word(0x8000_1234_5678_0000 + i).unwrap();
        }
        let m = PosInt::<16> {
            used: 16,
            words: [0xff55_3322_ff55_3322; 16],
        };
        let c = a.reduce_even(&m);
        assert_eq!(
            c.as_words(),
            &[
                0x1e0a0609caf9e1b2,
                0x1e0a0609caf9e1b4,
                0x1e0a0609caf9e1b6,
                0x1e0a0609caf9e1b8,
                0x1e0a0609caf9e1ba,
                0x1e0a0609caf9e1bc,
                0x1e0a0609caf9e1be,
                0x1e0a0609caf9e1c0,
                0x1e0a0609caf9e1c2,
                0x1e0a0609caf9e1c4,
                0x1e0a0609caf9e1c6,
                0x1e0a0609caf9e1c8,
                0x1e0a0609caf9e1ca,
                0x1e0a0609caf9e1cc,
                0x1e0a0609caf9e1ce,
                0x1e0a0609caf9e1d0
            ]
        );
    }
}
