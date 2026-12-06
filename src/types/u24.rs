use core::{
    fmt::{self, Binary, Debug, Display, LowerHex, Octal, UpperHex},
    hash::{Hash, Hasher},
    num::ParseIntError,
    ops::{
        Add, AddAssign, BitAnd, BitAndAssign, BitOr, BitOrAssign, BitXor, BitXorAssign, Deref,
        DerefMut, Div, DivAssign, Mul, MulAssign, Not, Rem, RemAssign, Shl, ShlAssign, Shr,
        ShrAssign, Sub, SubAssign,
    },
    str::FromStr,
};

#[cfg(feature = "alloc")]
extern crate alloc;

#[cfg(feature = "alloc")]
use alloc::vec::Vec;
use bytemuck::{NoUninit, Pod, Zeroable};
#[cfg(feature = "num-cast")]
use num_traits::NumCast;
use num_traits::{FromPrimitive, Num, One, ToBytes, ToPrimitive, Zero};

use crate::repr::U24Repr;
use crate::{TryFromIntError, u24};

#[allow(non_camel_case_types)]
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, Default)]
/// A 24-bit unsigned integer type.
///
/// The `U24` type represents a 24-bit unsigned integer. It provides a memory-efficient
/// alternative to `u32` when only 24 bits of precision are needed, while offering
/// a much larger range than `u16`.
///
/// This type is particularly suited to applications such as audio processing, graphics,
/// binary file manipulation, embedded systems, or networking protocols where 24-bit
/// unsigned integers are common.
///
/// ## Range
///
/// The valid value range is:
///
/// ```text
///   MIN = 0          // 0
///   MAX = 16_777_215 // 2^24 - 1
/// ```
///
/// ## Arithmetic
///
/// The operators never panic. `+`, `-`, `*`, `<<`, `>>` wrap around at the
/// 24-bit boundary in debug and release builds alike, and shift counts are taken modulo 24. The
/// `checked_*` and `saturating_*` methods give the other behaviours.
///
/// ## Division by zero
///
/// Unlike the built-in integers, `/` and `%` do not panic on a zero divisor: `x / 0` is `0` and
/// `x % 0` is `x`, so `(x / y) * y + x % y == x` holds for every `y`. The
/// assigning forms, `wrapping_div`, `wrapping_rem` and `saturating_div` follow the same rule.
/// Use [`U24::checked_div`] and [`U24::checked_rem`] to detect a zero divisor; they return
/// `None` for it. The Python `/`, `//` and `%` raise `ZeroDivisionError`, as Python's `int` does.
///
/// ## Memory Layout and Safety
///
/// `U24` is implemented as a `#[repr(transparent)]` wrapper around a 4-byte internal representation.
/// Although the logical width is 24 bits, one additional byte is used for alignment and padding control.
///
/// This struct:
///
/// - Contains **no uninitialized or padding bytes**
/// - Is **safe to use** with [`bytemuck::NoUninit`](https://docs.rs/bytemuck/latest/bytemuck/trait.NoUninit.html)
/// - Can be cast from `U24` to bytes or `u32` with [`bytemuck::cast_slice`] for use in FFI and
///   low-level applications
///
/// The top byte must be zero: a `U24` with any other top byte is undefined behaviour, and the
/// compiler uses that byte as a niche (`Option<U24>` is 4 bytes). Memory from elsewhere (a NumPy
/// array, a C buffer) therefore goes through a check before it is read as `U24`:
/// [`U24::try_from_bits_slice`] (one vectorised pass, no copy), or bytemuck's
/// `checked::try_cast_slice`, which uses the same rule through `CheckedBitPattern`.
/// [`U24::from_bits_slice_unchecked`] skips the check for data the caller has already checked
/// or built. [`U24::as_bits_slice`] goes the other way, from `U24` to `u32` words.
///
/// The layout is verified via compile-time assertions to ensure portability and correctness.
pub struct U24(U24Repr);

// Safety: repr(transparent) and so if U24Repr is Zeroable so should U24 be
unsafe impl Zeroable for U24 where U24Repr: Zeroable {}

// Safety: repr(transparent) and so if U24Repr is NoUninit so should U24 be
unsafe impl NoUninit for U24 where U24Repr: NoUninit {}

impl PartialOrd for U24 {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for U24 {
    #[inline]
    fn cmp(&self, other: &Self) -> core::cmp::Ordering {
        self.0.cmp(&other.0)
    }

    /// Restricts the value to `min..=max`, as [`U24::clamp`] does: when `min > max` the result
    /// is `max`, and there is no panic.
    #[inline]
    fn clamp(self, min: Self, max: Self) -> Self {
        Self::clamp(self, min, max)
    }
}

// SAFETY: `U24` has the size and alignment of `u32` and no padding, and a `u32` is a valid `U24`
// exactly when its top byte is zero, which is what `is_valid_bit_pattern` checks.
unsafe impl bytemuck::CheckedBitPattern for U24 {
    type Bits = u32;

    #[inline]
    fn is_valid_bit_pattern(bits: &u32) -> bool {
        bits & crate::TOP_BYTE == 0
    }
}

impl FromPrimitive for U24
where
    U24Repr: FromPrimitive,
{
    #[inline]
    fn from_i64(n: i64) -> Option<Self> {
        U24Repr::from_i64(n).map(Self)
    }

    #[inline]
    fn from_u64(n: u64) -> Option<Self> {
        U24Repr::from_u64(n).map(Self)
    }
}

// From<U24> for larger integer types (always succeeds)
impl From<U24> for u32 {
    #[inline]
    fn from(value: U24) -> Self {
        value.to_u32()
    }
}

impl From<U24> for u64 {
    #[inline]
    fn from(value: U24) -> Self {
        <Self as From<u32>>::from(value.to_u32())
    }
}

impl From<U24> for u128 {
    #[inline]
    fn from(value: U24) -> Self {
        <Self as From<u32>>::from(value.to_u32())
    }
}

impl From<U24> for usize {
    #[inline]
    fn from(value: U24) -> Self {
        value.to_u32() as Self
    }
}

impl U24 {
    /// The size of this integer type in bits
    pub const BITS: u32 = 24;

    /// The smallest value that can be represented by this integer type (0)
    pub const MIN: Self = u24!(U24Repr::MIN);

    /// The largest value that can be represented by this integer type (2<sup>24</sup> − 1).
    pub const MAX: Self = Self(unsafe { U24Repr::from_bits(U24Repr::MAX) });

    /// Creates a new `U24` with all bits set to zero.
    pub const ZERO: Self = Self(unsafe { U24Repr::from_bits(U24Repr::ZERO) });

    /// Returns a reference to the underlying 32-bit representation.
    ///
    /// The 24-bit value is stored in the lower 24 bits, with the upper 8 bits guaranteed to be zero.
    /// This method provides direct access to the internal bit representation for advanced use cases.
    #[inline]
    #[must_use]
    pub const fn as_bits(&self) -> &u32 {
        self.0.as_bits()
    }

    #[inline]
    const fn to_bits(self) -> u32 {
        self.0.to_bits()
    }

    /// Views a slice of `U24` as the 32-bit representation of each value. Every top byte is
    /// zero. No data is copied.
    ///
    /// This is the form to hand to code that takes `u32` words, such as a NumPy `uint32` array.
    #[inline]
    #[must_use]
    pub const fn as_bits_slice(values: &[Self]) -> &[u32] {
        // SAFETY: `U24` is `repr(transparent)` over `U24Repr`, which has the size and alignment
        // of `u32`, and every bit pattern is a valid `u32`.
        unsafe { core::slice::from_raw_parts(values.as_ptr().cast::<u32>(), values.len()) }
    }

    /// Views 32-bit words as `U24` values if every word has a zero top byte, or returns `None`.
    ///
    /// This is the checked way to read foreign memory, such as a NumPy array or a buffer from
    /// another library, as `U24`. The check is one pass over the slice; no data is copied.
    #[inline]
    #[must_use]
    pub fn try_from_bits_slice(bits: &[u32]) -> Option<&[Self]> {
        if crate::top_bytes_are_zero(bits) {
            // SAFETY: every top byte was checked to be zero.
            Some(unsafe { Self::from_bits_slice_unchecked(bits) })
        } else {
            None
        }
    }

    /// Mutable form of [`U24::try_from_bits_slice`]. Writing `U24` values through the view keeps
    /// every top byte zero.
    #[inline]
    #[must_use]
    pub fn try_from_bits_slice_mut(bits: &mut [u32]) -> Option<&mut [Self]> {
        if crate::top_bytes_are_zero(bits) {
            // SAFETY: every top byte was checked to be zero; the view borrows `bits` exclusively,
            // and every `U24` written through it has a zero top byte.
            Some(unsafe {
                core::slice::from_raw_parts_mut(bits.as_mut_ptr().cast::<Self>(), bits.len())
            })
        } else {
            None
        }
    }

    /// Views 32-bit words as `U24` values without checking them.
    ///
    /// For words this crate produced (for example through [`U24::as_bits_slice`]) or that the
    /// caller has already checked. Use [`U24::try_from_bits_slice`] for anything else.
    ///
    /// # Safety
    ///
    /// The top byte of every word (`word & 0xFF00_0000`) must be zero. A `U24` with any other
    /// top byte is undefined behaviour.
    #[inline]
    #[must_use]
    pub const unsafe fn from_bits_slice_unchecked(bits: &[u32]) -> &[Self] {
        // SAFETY: `U24` is `repr(transparent)` over `U24Repr`, which has the size and alignment of
        // `u32`; the caller guarantees each word has the zero top byte the type requires.
        unsafe { core::slice::from_raw_parts(bits.as_ptr().cast::<Self>(), bits.len()) }
    }

    /// Safety: see `U24Repr::from_bits`
    #[inline]
    const unsafe fn from_bits(bits: u32) -> Self {
        Self(unsafe { U24Repr::from_bits(bits) })
    }

    /// same as `Self::from_bits` but always truncates
    #[inline]
    const fn from_bits_truncate(bits: u32) -> Self {
        // the most significant byte is zeroed out
        Self(unsafe { U24Repr::from_bits(bits & U24Repr::BITS_MASK) })
    }

    /// Converts the 24-bit unsigned integer to a 32-bit unsigned integer.
    ///
    /// This is a zero-extending conversion.
    ///
    /// # Returns
    ///
    /// The 32-bit unsigned integer representation of this `U24`.
    #[inline]
    #[must_use]
    pub const fn to_u32(self) -> u32 {
        self.0.to_u32()
    }

    /// Creates a `U24` from a 32-bit unsigned integer.
    ///
    /// This method truncates the input to 24 bits if it's outside the valid range.
    ///
    /// # Arguments
    ///
    /// * `n` - The 32-bit unsigned integer to convert.
    ///
    /// # Returns
    ///
    /// A `U24` instance representing the input value (truncated to 24 bits).
    #[inline]
    #[must_use]
    pub const fn wrapping_from_u32(n: u32) -> Self {
        Self(U24Repr::wrapping_from_u32(n))
    }

    /// Creates a `U24` from a 32-bit unsigned integer.
    ///
    /// This method saturates the input if it's outside the valid range.
    ///
    /// # Arguments
    ///
    /// * `n` - The 32-bit unsigned integer to convert.
    ///
    /// # Returns
    ///
    /// A `U24` instance representing the input value (saturated to the valid range).
    #[inline]
    #[must_use]
    pub const fn saturating_from_u32(n: u32) -> Self {
        Self(U24Repr::saturating_from_u32(n))
    }

    /// Reverses the byte order of the integer.
    #[inline]
    #[must_use]
    pub const fn swap_bytes(self) -> Self {
        Self(self.0.swap_bytes())
    }

    /// Returns the number of ones in the 24-bit representation.
    #[inline]
    #[must_use]
    pub const fn count_ones(self) -> u32 {
        self.to_bits().count_ones()
    }

    /// Returns the number of zeros in the 24-bit representation.
    #[inline]
    #[must_use]
    pub const fn count_zeros(self) -> u32 {
        Self::BITS - self.count_ones()
    }

    /// Returns the number of leading zeros in the 24-bit representation.
    #[inline]
    #[must_use]
    pub const fn leading_zeros(self) -> u32 {
        self.to_bits().leading_zeros() - (u32::BITS - Self::BITS)
    }

    /// Returns the number of trailing zeros in the 24-bit representation.
    ///
    /// Zero has 24 trailing zeros.
    #[inline]
    #[must_use]
    pub const fn trailing_zeros(self) -> u32 {
        (self.to_bits() | (1 << Self::BITS)).trailing_zeros()
    }

    /// Returns the number of leading ones in the 24-bit representation.
    #[inline]
    #[must_use]
    pub const fn leading_ones(self) -> u32 {
        (self.to_bits() << (u32::BITS - Self::BITS)).leading_ones()
    }

    /// Returns the number of trailing ones in the 24-bit representation.
    #[inline]
    #[must_use]
    pub const fn trailing_ones(self) -> u32 {
        self.to_bits().trailing_ones()
    }

    /// Rotates the 24 bits left by `n` places, wrapping the bits that leave the top
    /// around to the bottom. `n` is taken modulo 24.
    #[inline]
    #[must_use]
    pub const fn rotate_left(self, n: u32) -> Self {
        let n = n % Self::BITS;
        let bits = self.to_bits();
        Self::from_bits_truncate((bits << n) | (bits >> (Self::BITS - n)))
    }

    /// Rotates the 24 bits right by `n` places, wrapping the bits that leave the bottom
    /// around to the top. `n` is taken modulo 24.
    #[inline]
    #[must_use]
    pub const fn rotate_right(self, n: u32) -> Self {
        self.rotate_left(Self::BITS - n % Self::BITS)
    }

    /// Reverses the order of the 24 bits.
    #[inline]
    #[must_use]
    pub const fn reverse_bits(self) -> Self {
        Self::from_bits_truncate(self.to_bits().reverse_bits() >> (u32::BITS - Self::BITS))
    }

    /// Converts self to little endian from the target's endianness.
    /// On little endian this is a no-op. On big endian the bytes are swapped.
    #[inline]
    #[must_use]
    pub const fn to_le(self) -> Self {
        Self(self.0.to_le())
    }

    /// Converts self to big endian from the target's endianness.
    /// On big endian this is a no-op. On little endian the bytes are swapped.
    #[inline]
    #[must_use]
    pub const fn to_be(self) -> Self {
        Self(self.0.to_be())
    }

    /// Return the memory representation of this integer as a byte array in native byte order.
    /// As the target platform's native endianness is used,
    /// portable code should use `to_be_bytes` or `to_le_bytes`, as appropriate, instead.
    #[inline]
    #[must_use]
    pub const fn to_ne_bytes(self) -> [u8; 3] {
        self.0.to_ne_bytes()
    }

    /// Create a native endian integer value from its representation as a byte array in little endian.
    #[inline]
    #[must_use]
    pub const fn to_le_bytes(self) -> [u8; 3] {
        self.0.to_le_bytes()
    }

    /// Return the memory representation of this integer as a byte array in big-endian (network) byte order.
    #[inline]
    #[must_use]
    pub const fn to_be_bytes(self) -> [u8; 3] {
        self.0.to_be_bytes()
    }

    /// Creates a `U24` from three bytes in **native endian** order.
    ///
    /// # Arguments
    ///
    /// * `bytes` - An array of 3 bytes representing the 24-bit unsigned integer.
    ///
    /// # Returns
    ///
    /// A `U24` instance containing the input bytes.
    #[inline]
    #[must_use]
    pub const fn from_ne_bytes(bytes: [u8; 3]) -> Self {
        Self(U24Repr::from_ne_bytes(bytes))
    }

    /// Creates a `U24` from three bytes in **little-endian** order.
    ///
    /// # Arguments
    ///
    /// * `bytes` - An array of 3 bytes representing the 24-bit unsigned integer in little-endian order.
    ///
    /// # Returns
    ///
    /// A `U24` instance containing the input bytes.
    #[inline]
    #[must_use]
    pub const fn from_le_bytes(bytes: [u8; 3]) -> Self {
        Self(U24Repr::from_le_bytes(bytes))
    }

    /// Creates a `U24` from three bytes in **big-endian** order.
    ///
    /// # Arguments
    ///
    /// * `bytes` - An array of 3 bytes representing the 24-bit unsigned integer in big-endian order.
    ///
    /// # Returns
    ///
    /// A `U24` instance with the bytes in the correct order.
    #[inline]
    #[must_use]
    pub const fn from_be_bytes(bytes: [u8; 3]) -> Self {
        Self(U24Repr::from_be_bytes(bytes))
    }

    /// Performs checked addition.
    ///
    /// # Arguments
    ///
    /// * `other` - The `U24` to add to this value.
    ///
    /// # Returns
    ///
    /// `Some(U24)` if the addition was successful, or `None` if it would overflow.
    pub fn checked_add(self, other: Self) -> Option<Self> {
        self.to_u32()
            .checked_add(other.to_u32())
            .and_then(Self::try_from_u32)
    }

    /// Performs checked subtraction.
    ///
    /// # Arguments
    ///
    /// * `other` - The `U24` to subtract from this value.
    ///
    /// # Returns
    ///
    /// `Some(U24)` if the subtraction was successful, or `None` if it would underflow.
    pub fn checked_sub(self, other: Self) -> Option<Self> {
        self.to_u32()
            .checked_sub(other.to_u32())
            .and_then(Self::try_from_u32)
    }

    /// Performs checked multiplication.
    ///
    /// # Arguments
    ///
    /// * `other` - The `U24` to multiply with this value.
    ///
    /// # Returns
    ///
    /// `Some(U24)` if the multiplication was successful, or `None` if it would overflow.
    pub fn checked_mul(self, other: Self) -> Option<Self> {
        self.to_u32()
            .checked_mul(other.to_u32())
            .and_then(Self::try_from_u32)
    }

    /// Performs checked division.
    ///
    /// # Arguments
    ///
    /// * `other` - The `U24` to divide this value by.
    ///
    /// # Returns
    ///
    /// `Some(U24)` if the division was successful, or `None` if the divisor is zero.
    pub fn checked_div(self, other: Self) -> Option<Self> {
        self.to_u32()
            .checked_div(other.to_u32())
            .and_then(Self::try_from_u32)
    }

    /// Performs checked integer remainder.
    ///
    /// # Arguments
    ///
    /// * `other` - The `U24` to divide this value by.
    ///
    /// # Returns
    ///
    /// `Some(U24)` if the remainder operation was successful, or `None` if the divisor is zero.
    pub fn checked_rem(self, other: Self) -> Option<Self> {
        self.to_u32()
            .checked_rem(other.to_u32())
            .and_then(Self::try_from_u32)
    }

    /// Wrapping (modular) addition. Computes `self + rhs`, wrapping around at the boundary of the type.
    #[inline]
    #[must_use]
    pub fn wrapping_add(self, rhs: Self) -> Self {
        self + rhs // Addition already wraps
    }

    /// Wrapping (modular) subtraction. Computes `self - rhs`, wrapping around at the boundary of the type.
    #[inline]
    #[must_use]
    pub fn wrapping_sub(self, rhs: Self) -> Self {
        self - rhs // Subtraction already wraps
    }

    /// Wrapping (modular) multiplication. Computes `self * rhs`, wrapping around at the boundary of the type.
    #[inline]
    #[must_use]
    pub fn wrapping_mul(self, rhs: Self) -> Self {
        self * rhs // Multiplication already wraps
    }

    /// Wrapping (modular) division. Computes `self / rhs`, wrapping around at the boundary of the type.
    ///
    /// # Division by zero
    ///
    /// A zero `rhs` gives `0` and does not panic, as for the `/` operator. Use
    /// [`U24::checked_div`] to get `None` instead.
    #[inline]
    #[must_use]
    pub fn wrapping_div(self, rhs: Self) -> Self {
        self / rhs // Division wraps (though less relevant for unsigned)
    }

    /// Wrapping (modular) remainder. Computes `self % rhs`, wrapping around at the boundary of the type.
    ///
    /// # Division by zero
    ///
    /// A zero `rhs` gives `self` and does not panic, as for the `%` operator. Use
    /// [`U24::checked_rem`] to get `None` instead.
    #[inline]
    #[must_use]
    pub fn wrapping_rem(self, rhs: Self) -> Self {
        self % rhs // Remainder wraps
    }

    /// Saturating integer addition. Computes `self + rhs`, saturating at the numeric bounds.
    #[inline]
    #[must_use]
    pub fn saturating_add(self, rhs: Self) -> Self {
        self.to_u32()
            .saturating_add(rhs.to_u32())
            .try_into()
            .unwrap_or(Self::MAX)
    }

    /// Saturating integer subtraction. Computes `self - rhs`, saturating at the numeric bounds.
    #[inline]
    #[must_use]
    pub fn saturating_sub(self, rhs: Self) -> Self {
        self.to_u32()
            .saturating_sub(rhs.to_u32())
            .try_into()
            .unwrap_or(Self::MIN)
    }

    /// Saturating integer multiplication. Computes `self * rhs`, saturating at the numeric bounds.
    #[inline]
    #[must_use]
    pub const fn saturating_mul(self, rhs: Self) -> Self {
        let result = self.to_u32().saturating_mul(rhs.to_u32());
        Self::saturating_from_u32(result)
    }

    /// Saturating integer division. Computes `self / rhs`, saturating at the numeric bounds.
    ///
    /// # Division by zero
    ///
    /// A zero `rhs` gives `0` and does not panic, as for the `/` operator. Use
    /// [`U24::checked_div`] to get `None` instead.
    #[inline]
    #[must_use]
    pub fn saturating_div(self, rhs: Self) -> Self {
        self / rhs // Division doesn't overflow for unsigned
    }

    /// Computes the minimum of `self` and `other`.
    #[inline]
    #[must_use]
    pub fn min(self, other: Self) -> Self {
        if self <= other { self } else { other }
    }

    /// Computes the maximum of `self` and `other`.
    #[inline]
    #[must_use]
    pub fn max(self, other: Self) -> Self {
        if self >= other { self } else { other }
    }

    /// Restricts the value to a certain interval.
    ///
    /// Returns `max` if `self` is greater than `max`, and `min` if `self` is less than `min`.
    /// Otherwise, returns `self`.
    ///
    /// # `min` greater than `max`
    ///
    /// Unlike std's `clamp`, this does not panic when `min > max`. The result is
    /// `self.max(min).min(max)`, which is `max` in that case. [`Ord::clamp`] on this type gives
    /// the same result.
    #[inline]
    #[must_use]
    pub fn clamp(self, min: Self, max: Self) -> Self {
        self.max(min).min(max)
    }

    /// Construct a U24 from `U24Bytes` in little-endian byte order.
    /// This is a convenience method for converting from the wire format.
    #[must_use]
    pub const fn from_bytes_le(bytes: U24Bytes) -> Self {
        bytes.to_u24_le()
    }

    /// Construct a U24 from `U24Bytes` in big-endian byte order.
    /// This is a convenience method for converting from the wire format.
    #[must_use]
    pub const fn from_bytes_be(bytes: U24Bytes) -> Self {
        bytes.to_u24_be()
    }

    /// Convert a U24 into `U24Bytes` in little-endian byte order.
    /// This is a convenience method for converting to the wire format.
    #[must_use]
    pub const fn to_bytes_le(self) -> U24Bytes {
        U24Bytes::from_u24_le(self)
    }

    /// Convert a U24 into `U24Bytes` in big-endian byte order.
    /// This is a convenience method for converting to the wire format.
    #[must_use]
    pub const fn to_bytes_be(self) -> U24Bytes {
        U24Bytes::from_u24_be(self)
    }

    /// Converts a byte slice in little-endian order to a Vec of U24 values.
    ///
    /// This method interprets the input byte slice as a sequence of 24-bit unsigned integers
    /// stored in little-endian format (least significant byte first). Each `U24` value
    /// requires exactly 3 bytes.
    ///
    /// # Arguments
    ///
    /// * `bytes` - A byte slice containing 24-bit unsigned integers in little-endian format.
    ///   The length must be a multiple of 3.
    ///
    /// # Returns
    ///
    /// `Some(Vec<U24>)` containing the parsed values, or `None` if the input slice
    /// length is not a multiple of 3.
    #[cfg(feature = "alloc")]
    pub fn read_u24s_le(bytes: &[u8]) -> Option<Vec<Self>> {
        if bytes.len() % 3 != 0 {
            return None;
        }

        let mut result = Vec::with_capacity(bytes.len() / 3);

        bytes.chunks_exact(3).for_each(|chunk| {
            result.push(Self::from_le_bytes([chunk[0], chunk[1], chunk[2]]));
        });

        Some(result)
    }

    /// Converts a byte slice in big-endian order to a Vec of U24 values.
    ///
    /// This method interprets the input byte slice as a sequence of 24-bit unsigned integers
    /// stored in big-endian format (most significant byte first). Each `U24` value
    /// requires exactly 3 bytes.
    ///
    /// # Arguments
    ///
    /// * `bytes` - A byte slice containing 24-bit unsigned integers in big-endian format.
    ///   The length must be a multiple of 3.
    ///
    /// # Returns
    ///
    /// `Some(Vec<U24>)` containing the parsed values, or `None` if the input slice
    /// length is not a multiple of 3.
    #[cfg(feature = "alloc")]
    pub fn read_u24s_be(bytes: &[u8]) -> Option<Vec<Self>> {
        if bytes.len() % 3 != 0 {
            return None;
        }

        let mut result = Vec::with_capacity(bytes.len() / 3);

        bytes.chunks_exact(3).for_each(|chunk| {
            result.push(Self::from_be_bytes([chunk[0], chunk[1], chunk[2]]));
        });

        Some(result)
    }

    /// Reads multiple `U24` values from a byte slice in little-endian format without length validation.
    ///
    /// # Safety
    ///
    /// The input slice length must be a multiple of 3 bytes. Undefined behavior will occur
    /// if this precondition is not met.
    ///
    /// # Arguments
    ///
    /// * `bytes` - A byte slice whose length must be a multiple of 3
    ///
    /// # Returns
    ///
    /// A vector containing the parsed `U24` values.
    #[cfg(feature = "alloc")]
    pub unsafe fn read_u24s_le_unchecked(bytes: &[u8]) -> Vec<Self> {
        debug_assert!(bytes.len() % 3 == 0);
        let chunks: &[U24Bytes] = bytemuck::cast_slice(bytes);
        chunks.iter().map(|b| b.to_u24_le()).collect()
    }

    /// Reads multiple `U24` values from a byte slice in big-endian format without length validation.
    ///
    /// # Safety
    ///
    /// The input slice length must be a multiple of 3 bytes. Undefined behavior will occur
    /// if this precondition is not met.
    ///
    /// # Arguments
    ///
    /// * `bytes` - A byte slice whose length must be a multiple of 3
    ///
    /// # Returns
    ///
    /// A vector containing the parsed `U24` values.
    #[cfg(feature = "alloc")]
    pub unsafe fn read_u24s_be_unchecked(bytes: &[u8]) -> Vec<Self> {
        debug_assert!(bytes.len() % 3 == 0);
        let chunks: &[U24Bytes] = bytemuck::cast_slice(bytes);
        chunks.iter().map(|b| b.to_u24_be()).collect()
    }

    /// Converts a slice of U24 values to a Vec of bytes in little-endian order.
    #[cfg(feature = "alloc")]
    pub fn write_u24s_le(values: &[Self]) -> Vec<u8> {
        let mut bytes = Vec::with_capacity(values.len() * 3);
        for &value in values {
            bytes.extend_from_slice(&value.to_le_bytes());
        }
        bytes
    }

    /// Converts a slice of U24 values to a Vec of bytes in big-endian order.
    #[cfg(feature = "alloc")]
    pub fn write_u24s_be(values: &[Self]) -> Vec<u8> {
        let mut bytes = Vec::with_capacity(values.len() * 3);
        for &value in values {
            bytes.extend_from_slice(&value.to_be_bytes());
        }
        bytes
    }
}

impl Not for U24 {
    type Output = Self;

    #[inline]
    fn not(self) -> Self::Output {
        let bits = !self.to_bits();
        // Safety: we mask off the MSB to ensure it's zero
        unsafe { Self::from_bits(bits & U24Repr::BITS_MASK) }
    }
}

impl Not for &U24 {
    type Output = U24;

    #[inline]
    fn not(self) -> Self::Output {
        Not::not(*self)
    }
}

impl Shl<u32> for U24 {
    type Output = Self;

    #[inline]
    fn shl(self, rhs: u32) -> Self::Output {
        // Match Rust's standard behavior: mask shift count to bit width
        let n = rhs % 24;
        Self::from_bits_truncate(self.to_bits() << n)
    }
}

impl Shl<u32> for &U24 {
    type Output = U24;

    #[inline]
    fn shl(self, rhs: u32) -> Self::Output {
        Shl::shl(*self, rhs)
    }
}

impl Shr<u32> for U24 {
    type Output = Self;

    #[inline]
    fn shr(self, rhs: u32) -> Self::Output {
        // Match Rust's standard behavior: mask shift count to bit width
        let n = rhs % 24;
        // For unsigned right shift, just shift the bits
        unsafe { Self::from_bits(self.to_bits() >> n) }
    }
}

impl Shr<u32> for &U24 {
    type Output = U24;

    #[inline]
    fn shr(self, rhs: u32) -> Self::Output {
        Shr::shr(*self, rhs)
    }
}

impl ShrAssign<u32> for U24 {
    #[inline]
    fn shr_assign(&mut self, rhs: u32) {
        *self = Shr::shr(*self, rhs);
    }
}

impl ShlAssign<u32> for U24 {
    #[inline]
    fn shl_assign(&mut self, rhs: u32) {
        *self = Shl::shl(*self, rhs);
    }
}

impl Hash for U24 {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.to_u32().hash(state);
    }
}

macro_rules! from_str {
    ($meth: ident($($args: tt)*)) => {
        u32::$meth($($args)*).and_then(|n| match U24::try_from_u32(n) {
            Some(value) => Ok(value),
            // The text names a value above the 24-bit range, so it is also above the `u8`
            // range, and parsing it as `u8` gives the `PosOverflow` error.
            None => u8::$meth($($args)*).map(U24::from_u8),
        })
    };
}

impl FromStr for U24 {
    type Err = ParseIntError;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        from_str!(from_str(s))
    }
}

// Implement num-traits for U24
impl ToPrimitive for U24 {
    #[inline]
    fn to_i64(&self) -> Option<i64> {
        Some(<i64 as From<u32>>::from(Self::to_u32(*self)))
    }

    #[inline]
    fn to_u64(&self) -> Option<u64> {
        Some(<u64 as From<u32>>::from(Self::to_u32(*self)))
    }

    #[inline]
    fn to_i32(&self) -> Option<i32> {
        let val = Self::to_u32(*self);
        if val > i32::MAX as u32 {
            None
        } else {
            Some(val as i32)
        }
    }

    #[inline]
    fn to_u32(&self) -> Option<u32> {
        Some(Self::to_u32(*self))
    }
}

/// Implementation of the `NumCast` trait for `U24`.
///
/// This allows safe casting from any type that implements `ToPrimitive`
/// to `U24`. The conversion returns `None` if the source value cannot
/// be represented within the 24-bit unsigned integer range [0, 16,777,215].
/// Negative values always return `None`.
#[cfg(feature = "num-cast")]
impl NumCast for U24 {
    /// Converts a value of type `T` to `U24`.
    ///
    /// # Arguments
    ///
    /// * `n` - The value to convert, which must implement `ToPrimitive`.
    ///
    /// # Returns
    ///
    /// * `Some(U24)` if the conversion succeeds and the value is within range.
    /// * `None` if the conversion fails, the value is out of range, or negative.
    ///
    /// # Examples
    ///
    /// ```
    /// use i24::{U24, u24};
    /// use num_traits::NumCast;
    ///
    /// // Successful conversions
    /// assert_eq!(<U24 as NumCast>::from(1000u32), Some(u24!(1000)));
    /// assert_eq!(<U24 as NumCast>::from(500i16), Some(u24!(500)));
    ///
    /// // Out of range or negative conversions
    /// assert_eq!(<U24 as NumCast>::from(20_000_000u32), None);
    /// assert_eq!(<U24 as NumCast>::from(-100i32), None);
    /// ```
    #[inline]
    fn from<T: ToPrimitive>(n: T) -> Option<Self> {
        // For U24, we need to handle both signed and unsigned sources
        // Try signed conversion first, then unsigned if that fails
        if let Some(as_i64) = n.to_i64() {
            // If we can convert to i64, check if it's non-negative and fits in U24
            if as_i64 >= 0 {
                return Self::try_from_i64(as_i64);
            }
        }

        // If that fails or is negative, try as unsigned
        n.to_u64().and_then(Self::try_from_u64)
    }
}

impl Zero for U24 {
    #[inline]
    fn zero() -> Self {
        Self::ZERO
    }

    #[inline]
    fn is_zero(&self) -> bool {
        Self::ZERO == *self
    }
}

impl One for U24 {
    #[inline]
    fn one() -> Self {
        Self::wrapping_from_u32(1)
    }
}

impl Num for U24 {
    type FromStrRadixErr = ParseIntError;

    /// Parses `str` in base `radix`.
    ///
    /// A `radix` outside `2..=36` returns an error of kind `InvalidDigit`, because no digit is
    /// valid in it.
    fn from_str_radix(str: &str, radix: u32) -> Result<Self, Self::FromStrRadixErr> {
        if !(2..=36).contains(&radix) {
            // A lone sign never parses and fails with `InvalidDigit`.
            return "-".parse::<u8>().map(Self::from_u8);
        }
        from_str!(from_str_radix(str, radix))
    }
}

// Implement arithmetic operations for U24 using a similar macro pattern
macro_rules! impl_U24_bin_op {
    ($(impl $op: ident = $assign: ident $assign_fn: ident { $($impl: tt)* })+) => {$(
        impl_U24_bin_op!(impl $op = $assign $assign_fn for U24 { $($impl)* });
        impl_U24_bin_op!(impl $op = $assign $assign_fn for &U24 { $($impl)* });
    )+};

    (impl $op: ident = $assign: ident $assign_fn: ident for $ty:ty {
         $(#[$attr: meta])*
         fn $meth: ident($self: tt, $other: ident) {
            $($impl: tt)*
         }
    }) => {
        impl $op<$ty> for U24 {
            type Output = Self;

            $(#[$attr])*
            #[inline]
            fn $meth($self, $other: $ty) -> Self {
                $($impl)*
            }
        }

        impl $op<$ty> for &U24 {
            type Output = U24;

            $(#[$attr])*
            #[inline]
            fn $meth(self, other: $ty) -> U24 {
                <U24 as $op<$ty>>::$meth(*self, other)
            }
        }

        impl $assign<$ty> for U24 {
            $(#[$attr])*
            #[inline]
            fn $assign_fn(&mut self, rhs: $ty) {
                *self = $op::$meth(*self, rhs)
            }
        }
    };
}

impl_U24_bin_op! {
    impl Add = AddAssign add_assign {
        fn add(self, other) {
            Self::from_bits_truncate(self.to_bits().wrapping_add(other.to_bits()))
        }
    }

    impl Sub = SubAssign sub_assign {
        fn sub(self, other) {
            Self::from_bits_truncate(self.to_bits().wrapping_sub(other.to_bits()))
        }
    }

    impl Mul = MulAssign mul_assign {
        fn mul(self, other) {
            Self::from_bits_truncate(self.to_bits().wrapping_mul(other.to_bits()))
        }
    }

    impl Div = DivAssign div_assign {
        /// Integer division, rounding down.
        ///
        /// # Division by zero
        ///
        /// Dividing by zero does not panic: `x / 0` is `0`, and `x % 0` is `x`, so
        /// `(x / y) * y + x % y == x` holds for every `y`. Use [`U24::checked_div`] to get
        /// `None` for a zero divisor instead.
        fn div(self, other) {
            // `other` is `U24` or `&U24`; `Borrow` reads both.
            let divisor = <U24>::to_u32(*core::borrow::Borrow::<U24>::borrow(&other));
            if divisor == 0 {
                return U24::ZERO;
            }
            Self::wrapping_from_u32(<U24>::to_u32(self).wrapping_div(divisor))
        }
    }

    impl Rem = RemAssign rem_assign {
        /// Remainder of integer division.
        ///
        /// # Division by zero
        ///
        /// The remainder by zero is the dividend: `x % 0` is `x`, matching `x / 0 == 0`. Use
        /// [`U24::checked_rem`] to get `None` for a zero divisor instead.
        fn rem(self, other) {
            // `other` is `U24` or `&U24`; `Borrow` reads both.
            let divisor = <U24>::to_u32(*core::borrow::Borrow::<U24>::borrow(&other));
            if divisor == 0 {
                return self;
            }
            Self::wrapping_from_u32(<U24>::to_u32(self).wrapping_rem(divisor))
        }
    }

    impl BitAnd = BitAndAssign bitand_assign {
        fn bitand(self, rhs) {
            let bits = self.to_bits() & rhs.to_bits();
            // Safety: both operands have MSB = 0, so result also has MSB = 0
            unsafe { U24::from_bits(bits) }
        }
    }

    impl BitOr = BitOrAssign bitor_assign {
        fn bitor(self, rhs) {
            let bits = self.to_bits() | rhs.to_bits();
            // Safety: both operands have MSB = 0, so result also has MSB = 0
            unsafe { U24::from_bits(bits) }
        }
    }

    impl BitXor = BitXorAssign bitxor_assign {
        fn bitxor(self, rhs) {
            let bits = self.to_bits() ^ rhs.to_bits();
            // Safety: both operands have MSB = 0, so result also has MSB = 0
            unsafe { U24::from_bits(bits) }
        }
    }
}

// Implement formatting traits for U24
macro_rules! impl_U24_fmt {
    ($(impl $name: path)+) => {$(
        impl $name for U24 {
            #[inline]
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                <u32 as $name>::fmt(&U24::to_u32(*self), f)
            }
        }
    )*};
}

macro_rules! impl_U24_bits_fmt {
    ($(impl $name: path)+) => {$(
        impl $name for U24 {
            #[inline]
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                <u32 as $name>::fmt(&self.to_bits(), f)
            }
        }
    )*};
}

impl_U24_fmt! {
    impl Display
    impl Debug
}

impl_U24_bits_fmt! {
    impl UpperHex
    impl LowerHex
    impl Octal
    impl Binary
}

// Implement ToBytes for U24 (similar to i24)
impl ToBytes for U24 {
    type Bytes = [u8; 3];

    fn to_be_bytes(&self) -> Self::Bytes {
        Self::to_be_bytes(*self)
    }

    fn to_le_bytes(&self) -> Self::Bytes {
        Self::to_le_bytes(*self)
    }
}

macro_rules! impl_from {
    ($($ty: ty : $func_name: ident),+ $(,)?) => {$(
        impl From<$ty> for U24 {
            fn from(value: $ty) -> Self {
                Self::$func_name(value)
            }
        }

        impl U24 {
            #[doc = concat!("Creates a `U24` from a `", stringify!($ty), "` value.")]
            ///
            /// This conversion is guaranteed to succeed as the source type fits within the 24-bit range.
            pub const fn $func_name(value: $ty) -> Self {
                Self(U24Repr::$func_name(value))
            }
        }
    )+};
}

macro_rules! impl_try {
    ($($ty: ty : $func_name: ident),+ $(,)?) => {$(
        impl TryFrom<$ty> for U24 {
            type Error = TryFromIntError;

            fn try_from(value: $ty) -> Result<Self, Self::Error> {
                // A value outside the 24-bit range is also outside the `u8` range, so the
                // `u8` conversion supplies the error.
                Self::$func_name(value).map_or_else(|| u8::try_from(value).map(Self::from_u8), Ok)
            }
        }

        impl U24 {
            #[doc = concat!("Tries to create a `U24` from a `", stringify!($ty), "` value.")]
            ///
            /// Returns `Some(U24)` if the value fits within the 24-bit unsigned range [0, 16,777,215],
            /// or `None` if the value is out of range.
            pub const fn $func_name(value: $ty) -> Option<Self> {
                match U24Repr::$func_name(value) {
                    Some(x) => Some(Self(x)),
                    None => None
                }
            }
        }
    )+};
}

impl_from! {
    u8: from_u8,
    u16: from_u16,
    bool: from_bool,
}

impl_try! {
    u32: try_from_u32,
    u64: try_from_u64,
    u128: try_from_u128,
    i32: try_from_i32,
    i64: try_from_i64,
    i128: try_from_i128,
}

/// Public 3-byte wire representation of an unsigned 24-bit integer.
///
/// This type represents the exact on-wire format of an `U24` value as 3 consecutive bytes.
/// Unlike the runtime `U24` type which is 4-byte aligned, `U24Bytes` is exactly 3 bytes
/// and can be safely used in packed structs for binary deserialization.
///
/// # Safety for Mixed Packed Structs
///
/// `U24Bytes` is designed to solve the problem of mixed packed structs containing both
/// standard types (like `u32`) and 24-bit integers. Since `bytemuck::Pod` forbids
/// packed structs with native integer fields, you should use byte-oriented types
/// like `U24Bytes` in your wire structs, then convert to native types.
///
/// # Examples
///
/// ```
/// use i24::U24Bytes;
///
/// // Convert from U24 to wire format
/// let value = i24::u24!(123456);
/// let wire_bytes = U24Bytes::from_u24_le(value);
///
/// // Convert back to U24
/// let recovered = wire_bytes.to_u24_le();
/// assert_eq!(value, recovered);
/// ```
///
/// For use in mixed packed structs, see the examples directory for complete patterns.
#[repr(transparent)]
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
#[cfg_attr(
    feature = "zerocopy",
    derive(zerocopy::FromBytes, zerocopy::Unaligned, zerocopy::IntoBytes)
)]
pub struct U24Bytes(pub [u8; 3]);

// Safety: U24Bytes is transparent over [u8; 3], which is always valid for any bit pattern
unsafe impl Pod for U24Bytes {}

// Safety: U24Bytes can be safely zero-initialized
unsafe impl Zeroable for U24Bytes {}

impl U24Bytes {
    /// Converts from little-endian byte array to `U24`.
    ///
    /// Interprets the 3-byte array as a little-endian unsigned integer.
    #[inline]
    #[must_use]
    pub const fn to_u24_le(self) -> U24 {
        U24::from_le_bytes(self.0)
    }

    /// Converts from big-endian byte array to `U24`.
    ///
    /// Interprets the 3-byte array as a big-endian unsigned integer.
    #[inline]
    #[must_use]
    pub const fn to_u24_be(self) -> U24 {
        U24::from_be_bytes(self.0)
    }

    /// Converts a `U24` to little-endian byte array representation.
    ///
    /// Returns a 3-byte array with the `U24` value in little-endian format.
    #[inline]
    #[must_use]
    pub const fn from_u24_le(value: U24) -> Self {
        Self(value.to_le_bytes())
    }

    /// Converts a `U24` to big-endian byte array representation.
    ///
    /// Returns a 3-byte array with the `U24` value in big-endian format.
    #[inline]
    #[must_use]
    pub const fn from_u24_be(value: U24) -> Self {
        Self(value.to_be_bytes())
    }

    /// Creates a `U24Bytes` from a 3-byte array.
    ///
    /// This is a wrapper constructor that stores the raw bytes without interpretation.
    #[inline]
    #[must_use]
    pub const fn from_bytes(bytes: [u8; 3]) -> Self {
        Self(bytes)
    }

    /// Returns the underlying 3-byte array.
    ///
    /// Extracts the raw bytes without any endianness conversion.
    #[inline]
    #[must_use]
    pub const fn to_bytes(self) -> [u8; 3] {
        self.0
    }
}

// Additional trait implementations for U24Bytes
impl AsRef<[u8; 3]> for U24Bytes {
    #[inline]
    fn as_ref(&self) -> &[u8; 3] {
        &self.0
    }
}

impl AsMut<[u8; 3]> for U24Bytes {
    #[inline]
    fn as_mut(&mut self) -> &mut [u8; 3] {
        &mut self.0
    }
}

impl AsRef<[u8]> for U24Bytes {
    #[inline]
    fn as_ref(&self) -> &[u8] {
        &self.0[..]
    }
}

impl AsMut<[u8]> for U24Bytes {
    #[inline]
    fn as_mut(&mut self) -> &mut [u8] {
        &mut self.0[..]
    }
}

impl From<[u8; 3]> for U24Bytes {
    #[inline]
    fn from(bytes: [u8; 3]) -> Self {
        Self(bytes)
    }
}

impl From<U24Bytes> for [u8; 3] {
    #[inline]
    fn from(i24_bytes: U24Bytes) -> Self {
        i24_bytes.0
    }
}

impl Deref for U24Bytes {
    type Target = [u8; 3];

    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl DerefMut for U24Bytes {
    #[inline]
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

// PyO3 implementations for U24Bytes
#[cfg(feature = "pyo3")]
mod u24_bytes_pyo3 {
    use super::U24Bytes;
    use pyo3::{
        conversion::{FromPyObject, IntoPyObject},
        prelude::*,
    };

    // IntoPyObject implementation for U24Bytes - converts to Python bytes
    impl<'py> IntoPyObject<'py> for U24Bytes {
        type Target = pyo3::types::PyBytes;
        type Output = Bound<'py, pyo3::types::PyBytes>;
        type Error = pyo3::PyErr;

        fn into_pyobject(self, py: Python<'py>) -> Result<Self::Output, Self::Error> {
            Ok(pyo3::types::PyBytes::new(py, &self.0))
        }
    }

    impl<'py> IntoPyObject<'py> for &U24Bytes {
        type Target = pyo3::types::PyBytes;
        type Output = Bound<'py, pyo3::types::PyBytes>;
        type Error = pyo3::PyErr;

        fn into_pyobject(self, py: Python<'py>) -> Result<Self::Output, Self::Error> {
            Ok(pyo3::types::PyBytes::new(py, &self.0))
        }
    }

    // FromPyObject implementation for U24Bytes - converts from Python bytes
    impl<'a, 'py> FromPyObject<'a, 'py> for U24Bytes {
        type Error = pyo3::PyErr;

        fn extract(obj: pyo3::Borrowed<'a, 'py, pyo3::PyAny>) -> PyResult<Self> {
            let py_bytes: &[u8] = obj.extract()?;
            let bytes: [u8; 3] = py_bytes.try_into().map_err(|_| {
                pyo3::exceptions::PyValueError::new_err(format!(
                    "Expected exactly 3 bytes for U24Bytes, got {}",
                    py_bytes.len()
                ))
            })?;
            Ok(Self(bytes))
        }
    }
}

// Add serde support for U24
#[cfg(feature = "serde")]
mod u24_serde {
    use super::U24;

    impl serde::Serialize for U24 {
        fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
        where
            S: serde::Serializer,
        {
            serializer.serialize_u32(self.to_u32())
        }
    }

    impl<'de> serde::Deserialize<'de> for U24 {
        fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
        where
            D: serde::Deserializer<'de>,
        {
            deserializer.deserialize_any(U24Visitor)
        }
    }

    struct U24Visitor;

    #[allow(unused_macros)]
    macro_rules! impl_deserialize_infallible {
        ($([$ty: path, $visit: ident, $from: ident])+) => {$(
            fn $visit<E>(self, v: $ty) -> Result<Self::Value, E> {
                Ok(U24::$from(v))
            }
        )*};
    }

    macro_rules! impl_deserialize_fallible {
        ($([$ty: path, $visit: ident, $try_from: ident])+) => {$(
            fn $visit<E>(self, v: $ty) -> Result<Self::Value, E> where E: serde::de::Error {
                U24::$try_from(v).ok_or_else(|| E::custom("U24 out of range!"))
            }
        )*};
    }

    impl serde::de::Visitor<'_> for U24Visitor {
        type Value = U24;

        fn expecting(&self, formatter: &mut core::fmt::Formatter) -> core::fmt::Result {
            formatter.write_str("an integer between 0 and 2^24-1")
        }

        // Use wrapping conversion for u8/u16 since they always fit in U24
        fn visit_u8<E>(self, v: u8) -> Result<Self::Value, E> {
            Ok(U24::wrapping_from_u32(v as u32))
        }

        fn visit_u16<E>(self, v: u16) -> Result<Self::Value, E> {
            Ok(U24::wrapping_from_u32(v as u32))
        }

        impl_deserialize_fallible! {
            [u32, visit_u32, try_from_u32]
        }

        // Manual implementations for larger unsigned types
        fn visit_u64<E>(self, v: u64) -> Result<Self::Value, E>
        where
            E: serde::de::Error,
        {
            if v > u32::MAX as u64 {
                return Err(E::custom("U24 out of range"));
            }
            U24::try_from_u32(v as u32).ok_or_else(|| E::custom("U24 out of range"))
        }

        fn visit_u128<E>(self, v: u128) -> Result<Self::Value, E>
        where
            E: serde::de::Error,
        {
            if v > u32::MAX as u128 {
                return Err(E::custom("U24 out of range"));
            }
            U24::try_from_u32(v as u32).ok_or_else(|| E::custom("U24 out of range"))
        }

        // Manual implementations for signed types
        fn visit_i32<E>(self, v: i32) -> Result<Self::Value, E>
        where
            E: serde::de::Error,
        {
            if v < 0 {
                return Err(E::custom("U24 cannot represent negative values"));
            }
            U24::try_from_u32(v as u32).ok_or_else(|| E::custom("U24 out of range"))
        }

        fn visit_i64<E>(self, v: i64) -> Result<Self::Value, E>
        where
            E: serde::de::Error,
        {
            if v < 0 {
                return Err(E::custom("U24 cannot represent negative values"));
            }
            if v > u32::MAX as i64 {
                return Err(E::custom("U24 out of range"));
            }
            U24::try_from_u32(v as u32).ok_or_else(|| E::custom("U24 out of range"))
        }

        fn visit_i128<E>(self, v: i128) -> Result<Self::Value, E>
        where
            E: serde::de::Error,
        {
            if v < 0 {
                return Err(E::custom("U24 cannot represent negative values"));
            }
            if v > u32::MAX as i128 {
                return Err(E::custom("U24 out of range"));
            }
            U24::try_from_u32(v as u32).ok_or_else(|| E::custom("U24 out of range"))
        }
    }
}

#[cfg(feature = "ndarray")]
mod ndarray_support {
    impl ndarray::ScalarOperand for crate::U24 {}
    impl ndarray::ScalarOperand for crate::U24Bytes {}
}

#[cfg(feature = "pyo3")]
pub mod python {
    use crate::U24;
    use crate::types::pynum::{BinOp, int_operand, overflow, round_to_digits, true_divide};
    use numpy::{Element, PyArrayDescr};
    use pyo3::Py;
    use pyo3::{
        IntoPyObjectExt,
        conversion::{FromPyObject, IntoPyObject},
        exceptions::{PyOverflowError, PyTypeError, PyValueError},
        prelude::*,
        pyclass::CompareOp,
        sync::PyOnceLock,
    };

    /// Python wrapper for the `U24` type.
    ///
    /// This struct provides Python bindings for the 24-bit unsigned integer type,
    /// allowing `U24` values to be used from Python code via `PyO3`.
    #[pyclass(name = "U24", frozen)]
    pub struct PyU24 {
        /// The wrapped `U24` value.
        pub value: U24,
    }

    impl PyU24 {
        const fn as_i128(&self) -> i128 {
            self.value.to_u32() as i128
        }

        /// Reads an operand that is either this type or a plain Python `int`.
        fn operand(obj: &Bound<'_, PyAny>) -> PyResult<Option<i128>> {
            if let Ok(same) = obj.cast::<Self>() {
                return Ok(Some(same.get().as_i128()));
            }
            int_operand(obj)
        }

        /// Runs `self op other`, or `other op self` when `reflected`, and checks the result
        /// against the range of `U24`.
        fn binary(
            &self,
            py: Python<'_>,
            other: &Bound<'_, PyAny>,
            op: BinOp,
            reflected: bool,
        ) -> PyResult<Py<PyAny>> {
            let Some(other) = Self::operand(other)? else {
                return Ok(py.NotImplemented());
            };
            let (lhs, rhs) = if reflected {
                (other, self.as_i128())
            } else {
                (self.as_i128(), other)
            };
            let value = op
                .apply(lhs, rhs)?
                .try_into()
                .ok()
                .and_then(U24::try_from_u32)
                .ok_or_else(|| overflow("U24", op.noun()))?;
            Ok(Py::new(py, Self { value })?.into_any())
        }
    }

    #[pymethods]
    impl PyU24 {
        #[new]
        #[pyo3(signature = (value: "int"), text_signature = "(value: int) -> None")]
        fn new(value: u32) -> PyResult<Self> {
            U24::try_from_u32(value).map_or_else(
                || {
                    Err(PyValueError::new_err(format!(
                        "Value {value} is out of range for U24 (0 to 16777215)"
                    )))
                },
                |v| Ok(Self { value: v }),
            )
        }

        #[staticmethod]
        #[pyo3(signature = (bytes: "list[int]", byteorder: "Literal['little', 'big', 'native']" = "native"), text_signature = "(bytes: list[int], byteorder: Optional[Literal['little', 'big', 'native']]>) -> U24")]
        fn from_bytes(bytes: &[u8], byteorder: Option<&str>) -> PyResult<Self> {
            let byte_array: [u8; 3] = bytes
                .try_into()
                .map_err(|_| PyValueError::new_err("bytes must be exactly 3 bytes long"))?;
            let value = match byteorder.unwrap_or("native") {
                "little" => U24::from_le_bytes(byte_array),
                "big" => U24::from_be_bytes(byte_array),
                "native" => U24::from_ne_bytes(byte_array),
                _ => {
                    return Err(PyValueError::new_err(
                        "byteorder must be 'little', 'big', or 'native'",
                    ));
                }
            };
            Ok(Self { value })
        }

        #[pyo3(signature = (), text_signature = "() -> int")]
        const fn to_int(&self) -> u32 {
            self.value.to_u32()
        }

        #[pyo3(signature = (byteorder: "Literal['little', 'big', 'native']" = "native"), text_signature = "(byteorder: Optional[Literal['little', 'big', 'native']]) -> list[int]")]
        fn to_bytes(&self, byteorder: Option<&str>) -> PyResult<Vec<u8>> {
            let bytes = match byteorder.unwrap_or("native") {
                "little" => self.value.to_le_bytes(),
                "big" => self.value.to_be_bytes(),
                "native" => self.value.to_ne_bytes(),
                _ => {
                    return Err(PyValueError::new_err(
                        "byteorder must be 'little', 'big', or 'native'",
                    ));
                }
            };
            Ok(bytes.to_vec())
        }

        fn __str__(&self) -> String {
            format!("{}", self.value.to_u32())
        }

        fn __repr__(&self) -> String {
            format!("U24({})", self.value.to_u32())
        }

        const fn __int__(&self) -> u32 {
            self.value.to_u32()
        }

        // Comparisons and arithmetic accept this type and plain Python ints. Any other
        // operand gives `NotImplemented`, so Python tries the other operand's reflected method.
        fn __richcmp__(
            &self,
            py: Python<'_>,
            other: &Bound<'_, PyAny>,
            op: CompareOp,
        ) -> PyResult<Py<PyAny>> {
            Self::operand(other)?.map_or_else(
                || Ok(py.NotImplemented()),
                |rhs| op.matches(self.as_i128().cmp(&rhs)).into_py_any(py),
            )
        }

        fn __add__(&self, py: Python<'_>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
            self.binary(py, other, BinOp::Add, false)
        }

        fn __radd__(&self, py: Python<'_>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
            self.binary(py, other, BinOp::Add, true)
        }

        fn __sub__(&self, py: Python<'_>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
            self.binary(py, other, BinOp::Sub, false)
        }

        fn __rsub__(&self, py: Python<'_>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
            self.binary(py, other, BinOp::Sub, true)
        }

        fn __mul__(&self, py: Python<'_>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
            self.binary(py, other, BinOp::Mul, false)
        }

        fn __rmul__(&self, py: Python<'_>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
            self.binary(py, other, BinOp::Mul, true)
        }

        fn __floordiv__(&self, py: Python<'_>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
            self.binary(py, other, BinOp::FloorDiv, false)
        }

        fn __rfloordiv__(&self, py: Python<'_>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
            self.binary(py, other, BinOp::FloorDiv, true)
        }

        fn __mod__(&self, py: Python<'_>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
            self.binary(py, other, BinOp::Mod, false)
        }

        fn __rmod__(&self, py: Python<'_>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
            self.binary(py, other, BinOp::Mod, true)
        }

        fn __and__(&self, py: Python<'_>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
            self.binary(py, other, BinOp::And, false)
        }

        fn __rand__(&self, py: Python<'_>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
            self.binary(py, other, BinOp::And, true)
        }

        fn __or__(&self, py: Python<'_>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
            self.binary(py, other, BinOp::Or, false)
        }

        fn __ror__(&self, py: Python<'_>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
            self.binary(py, other, BinOp::Or, true)
        }

        fn __xor__(&self, py: Python<'_>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
            self.binary(py, other, BinOp::Xor, false)
        }

        fn __rxor__(&self, py: Python<'_>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
            self.binary(py, other, BinOp::Xor, true)
        }

        fn __truediv__(&self, py: Python<'_>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
            let Some(rhs) = Self::operand(other)? else {
                return Ok(py.NotImplemented());
            };
            let (lhs, rhs) = (self.as_i128(), rhs);
            true_divide(lhs, rhs)?.into_py_any(py)
        }

        fn __rtruediv__(&self, py: Python<'_>, other: &Bound<'_, PyAny>) -> PyResult<Py<PyAny>> {
            let Some(rhs) = Self::operand(other)? else {
                return Ok(py.NotImplemented());
            };
            let (lhs, rhs) = (rhs, self.as_i128());
            true_divide(lhs, rhs)?.into_py_any(py)
        }

        fn __lshift__(&self, other: u32) -> PyResult<Self> {
            if other >= 32 {
                return Err(PyValueError::new_err("shift count out of range"));
            }
            let result = self.value.to_u32() << other;
            U24::try_from_u32(result).map_or_else(
                || Err(PyOverflowError::new_err("U24 left shift overflow")),
                |val| Ok(Self { value: val }),
            )
        }

        fn __rshift__(&self, other: u32) -> PyResult<Self> {
            if other >= 32 {
                return Err(PyValueError::new_err("shift count out of range"));
            }
            let result = self.value.to_u32() >> other;
            Ok(Self {
                value: U24::wrapping_from_u32(result),
            })
        }

        // Utility methods
        #[classattr]
        const fn min_value() -> Self {
            Self { value: U24::MIN }
        }

        #[classattr]
        const fn max_value() -> Self {
            Self { value: U24::MAX }
        }

        #[pyo3(signature = (), text_signature = "() -> int")]
        const fn count_ones(&self) -> u32 {
            self.value.count_ones()
        }

        #[pyo3(signature = (), text_signature = "() -> int")]
        const fn count_zeros(&self) -> u32 {
            self.value.count_zeros()
        }

        #[pyo3(signature = (), text_signature = "() -> int")]
        const fn leading_zeros(&self) -> u32 {
            self.value.leading_zeros()
        }

        #[pyo3(signature = (), text_signature = "() -> int")]
        const fn trailing_zeros(&self) -> u32 {
            self.value.trailing_zeros()
        }

        // Checked methods
        #[pyo3(signature = (other: "U24"), text_signature = "(other: U24) -> Optional[U24]")]
        fn checked_add(&self, other: &Self) -> Option<Self> {
            self.value
                .checked_add(other.value)
                .map(|v| Self { value: v })
        }

        #[pyo3(signature = (other: "U24"), text_signature = "(other: U24) -> Optional[U24]")]
        fn checked_sub(&self, other: &Self) -> Option<Self> {
            self.value
                .checked_sub(other.value)
                .map(|v| Self { value: v })
        }

        #[pyo3(signature = (other: "U24"), text_signature = "(other: U24) -> Optional[U24]")]
        fn checked_mul(&self, other: &Self) -> Option<Self> {
            self.value
                .checked_mul(other.value)
                .map(|v| Self { value: v })
        }

        #[pyo3(signature = (other: "U24"), text_signature = "(other: U24) -> Optional[U24]")]
        fn checked_div(&self, other: &Self) -> Option<Self> {
            self.value
                .checked_div(other.value)
                .map(|v| Self { value: v })
        }

        #[pyo3(signature = (other: "U24"), text_signature = "(other: U24) -> Optional[U24]")]
        const fn wrapping_add(&self, other: &Self) -> Self {
            let result = self.value.to_u32().wrapping_add(other.value.to_u32());
            Self {
                value: U24::wrapping_from_u32(result),
            }
        }

        #[pyo3(signature = (other: "U24"), text_signature = "(other: U24) -> U24")]
        const fn wrapping_sub(&self, other: &Self) -> Self {
            let result = self.value.to_u32().wrapping_sub(other.value.to_u32());
            Self {
                value: U24::wrapping_from_u32(result),
            }
        }

        #[pyo3(signature = (other: "U24"), text_signature = "(other: U24) -> U24")]
        const fn wrapping_mul(&self, other: &Self) -> Self {
            let result = self.value.to_u32().wrapping_mul(other.value.to_u32());
            Self {
                value: U24::wrapping_from_u32(result),
            }
        }

        #[pyo3(signature = (other: "U24"), text_signature = "(other: U24) -> U24")]
        const fn saturating_add(&self, other: &Self) -> Self {
            let result = self.value.to_u32().saturating_add(other.value.to_u32());
            Self {
                value: U24::saturating_from_u32(result),
            }
        }

        #[pyo3(signature = (other: "U24"), text_signature = "(other: U24) -> U24")]
        const fn saturating_sub(&self, other: &Self) -> Self {
            let result = self.value.to_u32().saturating_sub(other.value.to_u32());
            Self {
                value: U24::saturating_from_u32(result),
            }
        }

        #[pyo3(signature = (other: "U24"), text_signature = "(other: U24) -> U24")]
        const fn saturating_mul(&self, other: &Self) -> Self {
            let result = self.value.to_u32().saturating_mul(other.value.to_u32());
            Self {
                value: U24::saturating_from_u32(result),
            }
        }

        // Additional Python magic methods
        /// Equal to the hash of the equal Python `int`.
        const fn __hash__(&self) -> isize {
            self.value.to_u32() as isize
        }

        const fn __pos__(&self) -> Self {
            Self { value: self.value }
        }

        fn __invert__(&self) -> Self {
            let inverted = !self.value;
            Self { value: inverted }
        }

        // Pythonic method names
        #[pyo3(signature = (), text_signature = "() -> int")]
        const fn bit_length(&self) -> u32 {
            32 - self.value.to_u32().leading_zeros()
        }

        #[pyo3(signature = (), text_signature = "() -> int")]
        const fn bit_count(&self) -> u32 {
            self.value.to_u32().count_ones()
        }

        #[pyo3(signature = (), text_signature = "() -> tuple[int, int]")]
        const fn as_integer_ratio(&self) -> (u32, u32) {
            (self.value.to_u32(), 1)
        }

        #[pyo3(signature = (ndigits = None), text_signature = "($self, ndigits=None) -> U24")]
        fn __round__(&self, ndigits: Option<&Bound<'_, PyAny>>) -> PyResult<Self> {
            let Some(ndigits) = ndigits else {
                return Ok(Self { value: self.value });
            };
            let ndigits = int_operand(ndigits)?.ok_or_else(|| {
                PyTypeError::new_err(format!(
                    "'{}' object cannot be interpreted as an integer",
                    ndigits
                        .get_type()
                        .name()
                        .map_or_else(|_| "?".into(), |n| n.to_string())
                ))
            })?;
            round_to_digits(self.as_i128(), ndigits)
                .try_into()
                .ok()
                .and_then(U24::try_from_u32)
                .map(|value| Self { value })
                .ok_or_else(|| overflow("U24", "rounding"))
        }

        const fn __ceil__(&self) -> Self {
            Self { value: self.value }
        }

        const fn __floor__(&self) -> Self {
            Self { value: self.value }
        }

        const fn __trunc__(&self) -> Self {
            Self { value: self.value }
        }
    }

    /// NumPy element type for `U24`, with dtype `uint32`, so `PyArray<U24>` and
    /// `PyReadonlyArray<U24>` work.
    ///
    /// `U24` requires the top byte of each 4-byte value to be zero. Arrays created from `U24`
    /// values (by this crate, its siblings, or `PyArray::from_slice`) always satisfy this. NumPy
    /// arrays can hold any bytes, though, so validate an array from an untrusted source once,
    /// through its `u32` view, with [`U24::try_from_bits_slice`] before reading its elements as
    /// `U24`. The crate docs show the pattern. Element access itself has no extra cost.
    unsafe impl Element for U24 {
        const IS_COPY: bool = true;

        fn clone_ref(&self, _py: Python<'_>) -> Self {
            *self
        }

        fn get_dtype(py: Python<'_>) -> Bound<'_, PyArrayDescr> {
            // IMPORTANT: do not call `numpy::dtype::<U24>` here; that dispatches to
            // `U24::get_dtype` and will recurse.
            //
            // `U24` is a transparent wrapper over a `u32` representation where the top byte
            // is always zero, so exposing it as `uint32` is a correct and useful NumPy dtype.
            static DTYPE: PyOnceLock<Py<PyArrayDescr>> = PyOnceLock::new();

            DTYPE
                .get_or_init(py, || numpy::dtype::<u32>(py).unbind())
                .clone_ref(py)
                .into_bound(py)
        }
    }

    // IntoPyObject implementation for U24 - converts to Python int
    impl<'py> IntoPyObject<'py> for U24 {
        type Target = pyo3::types::PyInt;
        type Output = Bound<'py, pyo3::types::PyInt>;
        type Error = pyo3::PyErr;

        fn into_pyobject(self, py: Python<'py>) -> Result<Self::Output, Self::Error> {
            Ok(self.to_u32().into_pyobject(py)?)
        }
    }

    impl<'py> IntoPyObject<'py> for &U24 {
        type Target = pyo3::types::PyInt;
        type Output = Bound<'py, pyo3::types::PyInt>;
        type Error = pyo3::PyErr;

        fn into_pyobject(self, py: Python<'py>) -> Result<Self::Output, Self::Error> {
            Ok(self.to_u32().into_pyobject(py)?)
        }
    }

    // FromPyObject implementation for U24 - converts from Python int
    impl<'a, 'py> FromPyObject<'a, 'py> for U24 {
        type Error = pyo3::PyErr;

        fn extract(obj: pyo3::Borrowed<'a, 'py, pyo3::PyAny>) -> PyResult<Self> {
            let py_int: u32 = obj.extract()?;
            Self::try_from_u32(py_int).ok_or_else(|| {
                pyo3::exceptions::PyOverflowError::new_err(format!(
                    "Value {py_int} is out of range for U24 (0 to 16777215)"
                ))
            })
        }
    }
}

#[cfg(test)]
mod tests {

    #[test]
    fn clamp_with_min_above_max_is_defined() {
        use super::U24;

        let (lo, hi) = (U24::from_u8(2), U24::from_u8(9));
        for (x, want) in [
            (U24::MIN, lo),
            (U24::from_u8(5), U24::from_u8(5)),
            (U24::MAX, hi),
        ] {
            assert_eq!(x.clamp(lo, hi), want);
            assert_eq!(Ord::clamp(x, lo, hi), want);
        }
        for x in [U24::MIN, U24::from_u8(5), U24::MAX] {
            assert_eq!(x.clamp(hi, lo), lo);
            assert_eq!(Ord::clamp(x, hi, lo), lo);
        }
        assert_eq!(U24::MIN.cmp(&U24::MAX), core::cmp::Ordering::Less);
    }

    #[test]
    fn bits_slice_checked_view() {
        extern crate std;
        use super::U24;

        let values = [U24::MIN, U24::from_u8(1), U24::MAX];
        let bits = U24::as_bits_slice(&values);
        assert_eq!(bits, [0, 1, 0xFF_FFFF]);
        assert_eq!(U24::try_from_bits_slice(bits), Some(&values[..]));
        for bad in [0x0100_0000u32, 0xFF00_0000] {
            for at in 0..bits.len() {
                let mut foreign = std::vec::Vec::from(bits);
                foreign[at] |= bad;
                assert_eq!(U24::try_from_bits_slice(&foreign), None);
                assert!(U24::try_from_bits_slice_mut(&mut foreign).is_none());
            }
        }
        // SAFETY: every element came from `as_bits_slice`, so every top byte is zero.
        let unchecked = unsafe { U24::from_bits_slice_unchecked(bits) };
        assert_eq!(unchecked, values);
        let raw: [u32; 2] = [7, 0x8000_0000];
        assert!(bytemuck::checked::try_cast_slice::<u32, U24>(&raw).is_err());
        assert!(bytemuck::checked::try_cast_slice::<u32, U24>(&raw[..1]).is_ok());
    }

    #[test]
    #[allow(
        clippy::op_ref,
        reason = "the by-reference operator impls are under test"
    )]
    fn division_by_zero_is_defined() {
        use super::U24;

        let zero = U24::MIN;
        for x in [zero, U24::from_u8(1), U24::from_u8(200), U24::MAX] {
            assert_eq!(x / zero, zero);
            assert_eq!(x % zero, x);
            assert_eq!(&x / &zero, zero);
            assert_eq!(&x % zero, x);
            let mut y = x;
            y /= &zero;
            assert_eq!(y, zero);
            let mut y = x;
            y %= zero;
            assert_eq!(y, x);
            assert_eq!((x / zero) * zero + x % zero, x);
            assert_eq!(x.wrapping_div(zero), zero);
            assert_eq!(x.wrapping_rem(zero), x);
            assert_eq!(x.saturating_div(zero), zero);
            assert_eq!(x.checked_div(zero), None);
            assert_eq!(x.checked_rem(zero), None);
        }
    }

    #[test]
    fn parse_errors_have_the_std_kind() {
        use super::U24;
        use core::num::IntErrorKind;
        use core::str::FromStr;
        use num_traits::Num;

        let too_big = U24::from_str("16777216").expect_err("above U24::MAX");
        assert_eq!(too_big.kind(), &IntErrorKind::PosOverflow);
        let too_big = <U24 as Num>::from_str_radix("1000000", 16).expect_err("above U24::MAX");
        assert_eq!(too_big.kind(), &IntErrorKind::PosOverflow);
        assert_eq!(
            <U24 as Num>::from_str_radix("ff", 16).expect("in range"),
            U24::from_u8(255)
        );
        for radix in [0, 1, 37, u32::MAX] {
            let err = <U24 as Num>::from_str_radix("1", radix).expect_err("bad radix");
            assert_eq!(err.kind(), &IntErrorKind::InvalidDigit);
        }
    }

    #[test]
    fn try_from_out_of_range_is_an_error() {
        use super::U24;

        assert!(U24::try_from(16_777_216u32).is_err());
        assert!(U24::try_from(-1i32).is_err());
        assert!(U24::try_from(u128::MAX).is_err());
        assert_eq!(U24::try_from(16_777_215u32).expect("in range"), U24::MAX);
    }

    #[cfg(feature = "alloc")]
    #[test]
    fn slice_readers_decode_their_byte_order() {
        use super::U24;

        let values = [
            U24::try_from_u32(0x01_02_03).expect("value is in range"),
            U24::try_from_u32(0xAB_CD_EF).expect("value is in range"),
        ];
        let le = U24::write_u24s_le(&values);
        let be = U24::write_u24s_be(&values);
        assert_eq!(le, [0x03, 0x02, 0x01, 0xEF, 0xCD, 0xAB]);
        assert_eq!(be, [0x01, 0x02, 0x03, 0xAB, 0xCD, 0xEF]);

        assert_eq!(U24::read_u24s_le(&le).as_deref(), Some(&values[..]));
        assert_eq!(U24::read_u24s_be(&be).as_deref(), Some(&values[..]));
        // SAFETY: both lengths are multiples of 3.
        unsafe {
            assert_eq!(U24::read_u24s_le_unchecked(&le), values);
            assert_eq!(U24::read_u24s_be_unchecked(&be), values);
        }
        assert_eq!(U24::read_u24s_le(&le[..4]), None);
    }

    #[cfg(feature = "ndarray")]
    #[test]
    fn test_ndarray_scalar_operand() {
        // Test that U24 and U24Bytes implement ScalarOperand trait
        // This test mainly verifies the trait implementations compile correctly
        use ndarray::ScalarOperand;

        let u24_val = crate::u24!(100);
        let u24_bytes = super::U24Bytes([0x64, 0x00, 0x00]); // 100 in little endian

        // Test that we can use U24 as a scalar operand (trait bound check)
        fn check_scalar_operand<T: ScalarOperand>(_: T) {}
        check_scalar_operand(u24_val);
        check_scalar_operand(u24_bytes);

        // These operations should compile if ScalarOperand is properly implemented
        // Note: actual arithmetic depends on ndarray implementing ops for U24/u32
    }

    #[cfg(feature = "num-cast")]
    #[test]
    fn test_num_cast_trait() {
        use super::U24;
        use num_traits::NumCast;

        // Test successful conversions from various types
        assert_eq!(
            <U24 as NumCast>::from(1000u32),
            Some(U24::try_from_u32(1000).expect("value is in range"))
        );
        assert_eq!(
            <U24 as NumCast>::from(500u16),
            Some(U24::try_from_u32(500).expect("value is in range"))
        );
        assert_eq!(
            <U24 as NumCast>::from(100u8),
            Some(U24::try_from_u32(100).expect("value is in range"))
        );
        assert_eq!(
            <U24 as NumCast>::from(200i16),
            Some(U24::try_from_u32(200).expect("value is in range"))
        );
        assert_eq!(
            <U24 as NumCast>::from(50i8),
            Some(U24::try_from_u32(50).expect("value is in range"))
        );

        // Test out of range conversions return None
        assert_eq!(<U24 as NumCast>::from(20_000_000u32), None);
        assert_eq!(<U24 as NumCast>::from(-100i32), None); // Negative values
        assert_eq!(<U24 as NumCast>::from(-1i8), None); // Negative values

        // Test edge cases
        assert_eq!(<U24 as NumCast>::from(U24::MAX.to_u32()), Some(U24::MAX));
        assert_eq!(<U24 as NumCast>::from(U24::MIN.to_u32()), Some(U24::MIN));

        // Test floating point conversions
        assert_eq!(
            <U24 as NumCast>::from(1000.0f32),
            Some(U24::try_from_u32(1000).expect("value is in range"))
        );
        assert_eq!(
            <U24 as NumCast>::from(500.9f32),
            Some(U24::try_from_u32(500).expect("value is in range"))
        ); // Truncated
        assert_eq!(<U24 as NumCast>::from(1e10f64), None); // Too large
        assert_eq!(<U24 as NumCast>::from(-100.0f32), None); // Negative
    }

    mod bit_queries {
        use crate::U24;

        /// Every single-bit, single-hole and low-mask pattern plus a few fixed ones.
        fn samples() -> [u32; 80] {
            let mut out = [0u32; 80];
            let fixed = [
                0u32, 0x80, 0x7F_FFFF, 0x80_0000, 0xFF_FFFE, 0x01_0000, 0xFF_FFFF,
            ];
            let mut n = 0;
            while n < fixed.len() {
                out[n] = fixed[n];
                n += 1;
            }
            for i in 0..24 {
                out[n] = 1 << i;
                out[n + 24] = 0xFF_FFFF ^ (1 << i);
                n += 1;
            }
            n += 24;
            for i in 0..=24 {
                out[n] = (1u32 << i) - 1;
                n += 1;
            }
            assert_eq!(n, 80);
            out
        }

        fn bit(bits: u32, i: u32) -> bool {
            bits >> i & 1 == 1
        }

        fn from_pattern(bits: u32) -> U24 {
            U24::from_bits_truncate(bits)
        }

        fn pattern(value: U24) -> u32 {
            value.to_bits() & 0xFF_FFFF
        }

        #[test]
        fn bit_counts_use_24_bit_width() {
            for bits in samples() {
                let v = from_pattern(bits);
                let ones = (0..24).filter(|&i| bit(bits, i)).count() as u32;
                let leading_zeros = (0..24).take_while(|&i| !bit(bits, 23 - i)).count() as u32;
                let trailing_zeros = (0..24).take_while(|&i| !bit(bits, i)).count() as u32;
                let leading_ones = (0..24).take_while(|&i| bit(bits, 23 - i)).count() as u32;
                let trailing_ones = (0..24).take_while(|&i| bit(bits, i)).count() as u32;
                assert_eq!(v.count_ones(), ones, "{bits:#x}");
                assert_eq!(v.count_zeros(), 24 - ones, "{bits:#x}");
                assert_eq!(v.leading_zeros(), leading_zeros, "{bits:#x}");
                assert_eq!(v.trailing_zeros(), trailing_zeros, "{bits:#x}");
                assert_eq!(v.leading_ones(), leading_ones, "{bits:#x}");
                assert_eq!(v.trailing_ones(), trailing_ones, "{bits:#x}");
            }
        }

        #[test]
        fn bit_count_extremes() {
            let zero = U24::ZERO;
            assert_eq!(zero.count_ones(), 0);
            assert_eq!(zero.count_zeros(), 24);
            assert_eq!(zero.leading_zeros(), 24);
            assert_eq!(zero.trailing_zeros(), 24);
            assert_eq!(zero.leading_ones(), 0);
            assert_eq!(zero.trailing_ones(), 0);
            assert_eq!(from_pattern(1).leading_zeros(), 23);
            let all = from_pattern(0xFF_FFFF);
            assert_eq!(all.count_ones(), 24);
            assert_eq!(all.count_zeros(), 0);
            assert_eq!(all.leading_ones(), 24);
            assert_eq!(all.trailing_ones(), 24);
            assert_eq!(all.leading_zeros(), 0);
            assert_eq!(all.trailing_zeros(), 0);
        }

        #[test]
        fn rotations_wrap_within_24_bits() {
            for bits in samples() {
                let v = from_pattern(bits);
                for n in 0..=50u32 {
                    let k = n % 24;
                    let mut left = 0u32;
                    for i in 0..24 {
                        if bit(bits, i) {
                            left |= 1 << ((i + k) % 24);
                        }
                    }
                    assert_eq!(pattern(v.rotate_left(n)), left, "{bits:#x} rotl {n}");
                    assert_eq!(v.rotate_left(n).rotate_right(n), v);
                    assert_eq!(pattern(v.rotate_right(n)), pattern(v.rotate_left(24 - k)));
                }
            }
            assert_eq!(pattern(from_pattern(0x80_0001).rotate_left(1)), 0x00_0003);
            assert_eq!(pattern(from_pattern(0x00_0003).rotate_right(1)), 0x80_0001);
        }

        #[test]
        fn reverse_bits_reverses_24_bits() {
            assert_eq!(pattern(from_pattern(1).reverse_bits()), 0x80_0000);
            assert_eq!(pattern(from_pattern(0x00_00F0).reverse_bits()), 0x0F_0000);
            for bits in samples() {
                let v = from_pattern(bits);
                let reversed = pattern(v.reverse_bits());
                for i in 0..24 {
                    assert_eq!(bit(reversed, i), bit(bits, 23 - i), "{bits:#x}");
                }
                assert_eq!(v.reverse_bits().reverse_bits(), v);
            }
        }

        #[test]
        fn swap_bytes_swaps_the_three_bytes() {
            let v = from_pattern(0x12_34_56);
            assert_eq!(pattern(v.swap_bytes()), 0x56_34_12);
            assert_eq!(v.swap_bytes().swap_bytes(), v);
        }
    }
}
