# Changelog

## [2.5.0] - 2026-12-12

- Python: `I24` and `U24` work with plain `int`. Comparisons, `+ - * / // % & | ^` and their
  reflected forms accept an `int` on either side; results outside the range raise `OverflowError`,
  and unrelated types return `NotImplemented`. `round()` is supported, including negative
  `ndigits`. `hash` equals the hash of the equal `int`, so equal values are interchangeable as
  dict keys. `I24` and `U24` still do not mix.
- Python: `I24` `//` and `%` follow `int` (floor division, remainder with the sign of the
  divisor); they truncated towards zero. `I24.min_value // -1` raises `OverflowError`, not
  `ZeroDivisionError`.
- `I24` and `U24` gain `count_ones`, `count_zeros`, `leading_zeros`, `trailing_zeros`,
  `leading_ones`, `trailing_ones`, `rotate_left`, `rotate_right` and `reverse_bits`, all over the
  24-bit width.
- Python: the bit queries count over 24 bits. `I24(-1).count_ones()` is 24, not 32;
  `leading_zeros`, `count_zeros` and `trailing_zeros` of zero are 24 on both classes; and
  `I24.bit_length` of a negative value matches `int.bit_length`.
- The crate declares `rust-version = "1.85"`. `usize::is_multiple_of` (Rust 1.87) is no longer
  used, so every feature set builds on 1.85.
- Python: the `.pyi` stub now matches the built module. `U24.from_bytes` and `U24.to_bytes` are
  typed as `bytes`, not `list[int]`; `__round__` is removed because the classes do not define it;
  `__new__` replaces `__init__`; operator parameters are positional-only. The package ships
  `py.typed`.
- `-I24::ZERO` no longer panics with "attempt to add with overflow" in debug builds.
- `Num::from_str_radix` on `I24` and `U24` returns an `InvalidDigit` error for a radix outside
  `2..=36`; it panicked.
- Parsing a `U24` above `U24::MAX` gives an error of kind `PosOverflow`, as `u32` does; it gave
  `InvalidDigit`.
- Behaviour change: `/` and `%` on `I24` and `U24` no longer panic on a zero divisor. `x / 0` is
  `0` and `x % 0` is `x`, so `(x / y) * y + x % y == x` holds for every `y`. This covers the
  by-reference and assigning forms and `wrapping_div`, `wrapping_rem` and `saturating_div`.
  `checked_div` and `checked_rem` still return `None` for zero. The Python operators still raise
  `ZeroDivisionError`.
- The `I24` NumPy dtype (`V4`) is created when the Python module is imported, so a failure there
  is an import error. Rust code that uses the type without importing the module gets the same
  dtype, built through the NumPy C API.
- `clamp` on `I24` and `U24`, inherent and through `Ord::clamp`, no longer panics when
  `min > max`; the result is `self.max(min).min(max)`, which is `max`. std's `clamp` panics
  there. `PartialOrd` and `Ord` are implemented by hand for this; the ordering is unchanged.
- New: `I24`/`U24::try_from_bits_slice` and `try_from_bits_slice_mut` view `u32` words as values
  after checking every top byte in one vectorised pass, without copying.
  `from_bits_slice_unchecked` is the `unsafe` form for data that is already checked, and
  `as_bits_slice` views values as `u32` words. Both types implement `bytemuck::CheckedBitPattern`,
  so `bytemuck::checked::try_cast_slice` also works.
- The docs state the types' invariant: the top byte of each 4-byte value must be zero. Arrays this
  crate creates always satisfy it; the `numpy::Element` docs and the crate docs show how to
  validate an untrusted NumPy array once with `try_from_bits_slice` before reading it as
  `I24`/`U24`.
- Doc examples, the README and `examples/` use `?` and the `i24!`/`u24!` macros instead of
  `unwrap` and `expect`. Clippy denies `unwrap`, `expect`, `panic!`, `unreachable!`, `todo!` and
  `unimplemented!` outside test code.

## [2.4.0] - 2026-12-02

- **Breaking:** `I24::read_i24s_le_slice` and `I24::read_i24s_le_slice_unchecked` return
  `&[I24Bytes]`. They returned `&[I24]`, which takes 4 bytes a value, so values were wrong and
  reads went past the end of the input. Read each value with `I24Bytes::to_i24_le`.
- The crate builds on big-endian targets.

## [2.3.6] - 2026-11-25

- The `pyo3` feature no longer enables pyo3's `experimental-inspect`. It embedded
  introspection data and exported symbols in every Python extension built on this
  crate, and nothing reads them.
- `U24::read_u24s_le` decoded each value as big-endian. It now reads little-endian,
  as its name, its documentation and `read_u24s_le_unchecked` say.

## [2.3.5] - 2026-07-08

- The `pyo3` feature no longer enables pyo3's deprecated `extension-module` feature.

## [2.3.4] - 2026-06-22

- pyo3 and numpy 0.29.

## [2.3.3] - 2026-02-09

- Made calls to From traits more explicit to avoid ambiguity and ensure correct method resolution.

## [2.3.2] - 2026-02-09

- README tweaks mostly

## [2.3.0/1] - 2026-02-09

- Freshened up python bindings.
- Added docs for the python bindings.

## [2.2.7] - 2025-12-16

- Fix Numpy Infinite recursion bug in I24 and U24

## [2.2.6] - 2025-12-01

### Enhanced Python Integration

- **PyO3 improvements** for better Python interoperability:
  - Added `IntoPyObject` and `FromPyObject` traits for `I24`, `U24`, `I24Bytes`, and `U24Bytes`
  - Enables seamless conversion between Rust and Python without manual wrapper calls
  - Automatic type extraction in function parameters

### New Methods

- **Enhanced Python operators**:
- `__hash__()` - Enables use in Python sets and dictionaries
- `__abs__()` - Absolute value with proper overflow handling (I24 only)
- `__neg__()` - Negation with overflow checking (I24 only)
- `__pos__()` - Unary plus operator
- `__invert__()` - Bitwise NOT operation
- **Direct integer comparisons**: `__eq_int__()`, `__ne_int__()`, `__lt_int__()`, `__le_int__()`, `__gt_int__()`, `__ge_int__()`
- Support for both signed (i32) and unsigned (u32) integer comparisons
- **`bit_length()`** - Returns number of bits needed to represent the value
- **`bit_count()`** - Population count (number of 1 bits)
- **`as_integer_ratio()`** - Returns (value, 1) tuple for Python compatibility
- **Mathematical operations**: `__round__()`, `__ceil__()`, `__floor__()`, `__trunc__()`


## \[2.2.2] - 2025-10-28

- Version bump of pyo3 and numpy.
- cargo fmt
- Formatting changes to changelog

## \[2.2.0] – 2025-09-02

### Breaking Changes

Breaking things is annoying but I think these changes are important in the long term and better to bite the bullet now.

- The primary types `i24` and `u24` have been moved into their own modules and renamed to `I24` and `U24`.
  This avoids confusion between the crate name (`i24`), the macro (`i24!`), and the struct (`i24`), which previously shared identifiers.
  While the rename requires migration effort, it should reduce long-term ambiguity.
- DiskMethods has been removed in favour of the inherent methods on the `I24` and `U24` types.
  This is a much more focused approach and integrates with the feature-flag system.

### Added

- **`U24` type**: A 24-bit unsigned integer with full arithmetic operations and trait implementations.
- **Bulk I/O methods** on `I24` for safe and unchecked parsing/writing of byte slices:

  - `I24::read_i24s_{be,le,ne}()`
  - `I24::read_i24s_{be,le,ne}_unchecked()` (with `debug_assert!`)
  - `I24::write_i24s_{be,le,ne}()`
- **`u24!` macro** for compile-time checked construction of unsigned 24-bit values.
- **`PackedStruct` trait** for mixed-type serialization.
- **Wire types**: Organises binary format handling (replaces `DiskMethods`).
- **Python bindings**:

  - Full PyO3 integration for `I24` and `U24`.
  - Comprehensive arithmetic, comparison, and bitwise operator support.
- **Safety documentation** for all `unsafe` functions.

### Changed

- **API migration**: `I24DiskMethods` trait is removed in favour of inherent `I24` methods.
- **Improved error handling** in division/remainder operations via correct method resolution.
- **Code organisation**: Large `lib.rs` split into modules (notably a dedicated `types` module).
- **Documentation**: Expanded examples and guidance; warnings enabled for missing docs.
- **Macros**: Extended to support `U24`.

### Technical

- **Clippy warnings**: Targeted lints enabled to maintain code quality.
- **Strict compiler compliance**: Crate now builds cleanly with `-D warnings`.
- **Testing**: Zero regressions; added new property tests.
- **Memory layout verification**: Compile-time assertions for `U24`.
- **Cross-platform correctness**: Proper big-endian and little-endian handling.
- **Inlining**: Reduced from `#[inline(always)]` to `#[inline]`, letting the compiler optimise appropriately.

## [2.1.0] – 2025-04-30

### Added

- **Disk deserialization API** via the new `I24DiskMethods` trait:
  - `read_i24s_{be, le, ne}()` for safe parsing of `&[u8]` into `Vec<i24>`
  - `read_i24s_{be, le, ne}_unchecked()` for fast unchecked variants (assumes length multiple of 3)
  - `write_i24s_{be, le, ne}()` for writing a `&[i24]` as `Vec<u8>` in 3-byte format
- Implemented internal `DiskI24` type to enable zero-copy deserialization using `bytemuck::cast_slice`

### Changed

- Expanded documentation for the `i24` type:
  - Describes memory layout, safety guarantees, `NoUninit` compatibility
  - Details disk I/O patterns and endian-aware methods
- Marked the crate as **safe for use with `bytemuck::NoUninit`** and explained limitations
- Updated README

### Removed

- Removed bytemuck `Pod` trait for `i24` struct.
