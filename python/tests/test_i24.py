"""Smoke tests for the I24 and U24 Python bindings."""

import math

import pytest

from i24 import I24, U24

I24_MIN, I24_MAX = -(2**23), 2**23 - 1
U24_MAX = 2**24 - 1


# Construction and limits


@pytest.mark.parametrize("value", [I24_MIN, -1, 0, 1, I24_MAX])
def test_i24_construction_roundtrip(value):
    assert I24(value).to_int() == value
    assert int(I24(value)) == value


@pytest.mark.parametrize("value", [0, 1, 2**23, U24_MAX])
def test_u24_construction_roundtrip(value):
    assert U24(value).to_int() == value
    assert int(U24(value)) == value


def test_class_limits():
    assert I24.min_value == I24(I24_MIN)
    assert I24.max_value == I24(I24_MAX)
    assert U24.min_value == U24(0)
    assert U24.max_value == U24(U24_MAX)


@pytest.mark.parametrize("value", [I24_MIN - 1, I24_MAX + 1, 2**31 - 1, -(2**31)])
def test_i24_out_of_range_is_value_error(value):
    with pytest.raises(ValueError):
        I24(value)


@pytest.mark.parametrize("value", [U24_MAX + 1, 2**32 - 1])
def test_u24_out_of_range_is_value_error(value):
    with pytest.raises(ValueError):
        U24(value)


@pytest.mark.parametrize("value", [2**31, -(2**31) - 1, 2**40])
def test_i24_beyond_i32_is_overflow_error(value):
    with pytest.raises(OverflowError):
        I24(value)


@pytest.mark.parametrize("value", [-1, 2**32, 2**40])
def test_u24_negative_or_beyond_u32_is_overflow_error(value):
    with pytest.raises(OverflowError):
        U24(value)


@pytest.mark.parametrize("cls", [I24, U24])
@pytest.mark.parametrize("value", [1.5, "1", None, b"1"])
def test_construction_rejects_non_integers(cls, value):
    with pytest.raises(TypeError):
        cls(value)


def test_values_are_immutable():
    x = I24(1)
    with pytest.raises(AttributeError):
        x.value = 2
    with pytest.raises(AttributeError):
        x.extra = 2


# Text, equality, hashing, ordering


def test_str_and_repr():
    assert str(I24(-9)) == "-9"
    assert repr(I24(-9)) == "I24(-9)"
    assert str(U24(9)) == "9"
    assert repr(U24(9)) == "U24(9)"


@pytest.mark.parametrize("cls", [I24, U24])
def test_equality_hash_and_ordering(cls):
    a, b = cls(3), cls(5)
    assert a == cls(3)
    assert a != b
    assert a < b and a <= b and b > a and b >= a
    assert not a > b
    assert hash(a) == hash(cls(3))
    assert {a: "x"}[cls(3)] == "x"
    assert sorted([b, a]) == [a, b]
    assert max(a, b) == b


def test_different_types_do_not_compare():
    assert I24(3) != U24(3)
    with pytest.raises(TypeError):
        I24(1) < U24(3)


# Arithmetic


def test_i24_arithmetic():
    assert I24(2) + I24(3) == I24(5)
    assert I24(2) - I24(3) == I24(-1)
    assert I24(-4) * I24(3) == I24(-12)
    assert I24(7) // I24(2) == I24(3)
    assert I24(-7) // I24(2) == I24(-3)
    assert I24(-7) % I24(2) == I24(-1)
    assert I24(7) / I24(2) == 3.5
    assert isinstance(I24(7) / I24(2), float)


def test_u24_arithmetic():
    assert U24(2) + U24(3) == U24(5)
    assert U24(3) - U24(2) == U24(1)
    assert U24(4) * U24(3) == U24(12)
    assert U24(7) // U24(2) == U24(3)
    assert U24(7) % U24(2) == U24(1)
    assert U24(7) / U24(2) == 3.5


@pytest.mark.parametrize("cls", [I24, U24])
def test_division_by_zero(cls):
    one, zero = cls(1), cls(0)
    with pytest.raises(ZeroDivisionError):
        one / zero
    with pytest.raises(ZeroDivisionError):
        one // zero
    with pytest.raises(ZeroDivisionError):
        one % zero


def test_i24_overflow_raises():
    with pytest.raises(OverflowError):
        I24.max_value + I24(1)
    with pytest.raises(OverflowError):
        I24.min_value - I24(1)
    with pytest.raises(OverflowError):
        I24.max_value * I24(2)
    with pytest.raises(OverflowError):
        -I24.min_value
    with pytest.raises(OverflowError):
        abs(I24.min_value)


def test_u24_overflow_raises():
    with pytest.raises(OverflowError):
        U24.max_value + U24(1)
    with pytest.raises(OverflowError):
        U24(0) - U24(1)
    with pytest.raises(OverflowError):
        U24(2**23) * U24(2)


def test_unary_operators():
    assert -I24(5) == I24(-5)
    assert +I24(5) == I24(5)
    assert abs(I24(-5)) == I24(5)
    assert +U24(5) == U24(5)
    assert ~I24(0) == I24(-1)
    assert ~U24(0) == U24.max_value
    assert ~~I24(1234) == I24(1234)


def test_arithmetic_rejects_plain_ints():
    with pytest.raises(TypeError):
        I24(1) + 1
    with pytest.raises(TypeError):
        1 + U24(1)


# Bitwise


def test_bitwise_operators():
    assert I24(0b1100) & I24(0b1010) == I24(0b1000)
    assert I24(0b1100) | I24(0b1010) == I24(0b1110)
    assert I24(0b1100) ^ I24(0b1010) == I24(0b0110)
    assert U24(0b1100) & U24(0b1010) == U24(0b1000)
    assert U24(0b1100) | U24(0b1010) == U24(0b1110)
    assert U24(0b1100) ^ U24(0b1010) == U24(0b0110)


def test_shifts():
    assert I24(1) << 22 == I24(2**22)
    assert I24(-8) >> 1 == I24(-4)
    assert U24(1) << 23 == U24(2**23)
    assert U24(8) >> 3 == U24(1)


def test_shift_errors():
    with pytest.raises(OverflowError):
        I24(1) << 23
    with pytest.raises(OverflowError):
        U24(1) << 24
    for cls in (I24, U24):
        with pytest.raises(ValueError):
            cls(1) << 32
        with pytest.raises(ValueError):
            cls(1) >> 32


def _bit_pattern(value):
    """The value's 24 bits as an unsigned int."""
    return value & 0xFFFFFF


def _bit_string(value):
    return format(_bit_pattern(value), "024b")


I24_BIT_VALUES = sorted(
    {I24_MIN, I24_MIN + 1, -255, -8, -5, -2, -1, 0, 1, 2, 5, 8, 255, I24_MAX}
    | {1 << i for i in range(23)}
    | {-(1 << i) for i in range(23)}
)
U24_BIT_VALUES = sorted(
    {0, 1, 2, 5, 8, 255, 2**23 - 1, 2**23, U24_MAX - 1, U24_MAX}
    | {1 << i for i in range(24)}
    | {(1 << i) - 1 for i in range(25)}
)
BIT_CASES = [(I24, v) for v in I24_BIT_VALUES] + [(U24, v) for v in U24_BIT_VALUES]


@pytest.mark.parametrize(("cls", "value"), BIT_CASES)
def test_bit_queries_use_24_bit_width(cls, value):
    bits = _bit_string(value)
    x = cls(value)
    assert x.count_ones() == bits.count("1")
    assert x.count_zeros() == bits.count("0")
    assert x.leading_zeros() == len(bits) - len(bits.lstrip("0"))
    assert x.trailing_zeros() == len(bits) - len(bits.rstrip("0"))


@pytest.mark.parametrize(("cls", "value"), BIT_CASES)
def test_bit_length_and_bit_count_match_python_int(cls, value):
    assert cls(value).bit_length() == value.bit_length()
    assert cls(value).bit_count() == value.bit_count()


@pytest.mark.parametrize("cls", [I24, U24])
def test_bit_query_extremes(cls):
    zero = cls(0)
    assert zero.count_ones() == 0
    assert zero.count_zeros() == 24
    assert zero.leading_zeros() == 24
    assert zero.trailing_zeros() == 24
    assert zero.bit_length() == 0
    assert cls(1).leading_zeros() == 23
    assert cls(1).count_zeros() == 23


def test_i24_bit_query_known_values():
    assert I24(-1).count_ones() == 24
    assert I24(-1).count_zeros() == 0
    assert I24(-1).leading_zeros() == 0
    assert I24(-1).trailing_zeros() == 0
    assert I24(-1).bit_length() == 1
    assert I24(-8).bit_length() == 4
    assert I24(I24_MIN).bit_length() == 24
    assert I24(I24_MIN).leading_zeros() == 0
    assert I24(I24_MIN).trailing_zeros() == 23
    assert I24(I24_MIN).count_ones() == 1
    assert I24(I24_MAX).leading_zeros() == 1
    assert I24(I24_MAX).count_ones() == 23
    assert I24(-5).bit_count() == 2


def test_u24_bit_query_known_values():
    assert U24(U24_MAX).count_ones() == 24
    assert U24(U24_MAX).leading_zeros() == 0
    assert U24(U24_MAX).bit_length() == 24
    assert U24(2**23).leading_zeros() == 0
    assert U24(2**23).trailing_zeros() == 23
    assert U24(255).bit_length() == 8
    assert U24(7).bit_count() == 3


# Checked, wrapping and saturating arithmetic


def test_checked_arithmetic():
    assert I24(1).checked_add(I24(2)) == I24(3)
    assert I24.max_value.checked_add(I24(1)) is None
    assert I24.min_value.checked_sub(I24(1)) is None
    assert I24.max_value.checked_mul(I24(2)) is None
    assert I24(6).checked_div(I24(3)) == I24(2)
    assert I24(6).checked_div(I24(0)) is None
    assert U24(1).checked_add(U24(2)) == U24(3)
    assert U24(0).checked_sub(U24(1)) is None
    assert U24.max_value.checked_mul(U24(2)) is None
    assert U24(6).checked_div(U24(0)) is None


def test_wrapping_arithmetic():
    assert I24.max_value.wrapping_add(I24(1)) == I24.min_value
    assert I24.min_value.wrapping_sub(I24(1)) == I24.max_value
    assert I24(2**22).wrapping_mul(I24(2)) == I24.min_value
    assert U24.max_value.wrapping_add(U24(1)) == U24(0)
    assert U24(0).wrapping_sub(U24(1)) == U24.max_value
    assert U24(2**23).wrapping_mul(U24(2)) == U24(0)


def test_saturating_arithmetic():
    assert I24.max_value.saturating_add(I24(1)) == I24.max_value
    assert I24.min_value.saturating_sub(I24(1)) == I24.min_value
    assert I24.min_value.saturating_mul(I24(2)) == I24.min_value
    assert I24.max_value.saturating_mul(I24(2)) == I24.max_value
    assert U24.max_value.saturating_add(U24(1)) == U24.max_value
    assert U24(0).saturating_sub(U24(1)) == U24(0)
    assert U24.max_value.saturating_mul(U24(2)) == U24.max_value


# Bytes


@pytest.mark.parametrize("value", [I24_MIN, -2, -1, 0, 1, 0x010203, I24_MAX])
@pytest.mark.parametrize("order", ["little", "big", "native"])
def test_i24_bytes_roundtrip(value, order):
    raw = I24(value).to_bytes(order)
    assert isinstance(raw, bytes) and len(raw) == 3
    assert I24.from_bytes(raw, order) == I24(value)


@pytest.mark.parametrize("value", [0, 1, 0x010203, 2**23, U24_MAX])
@pytest.mark.parametrize("order", ["little", "big", "native"])
def test_u24_bytes_roundtrip(value, order):
    raw = U24(value).to_bytes(order)
    assert isinstance(raw, bytes) and len(raw) == 3
    assert U24.from_bytes(raw, order) == U24(value)


def test_byte_layout():
    assert I24(0x010203).to_bytes("little") == b"\x03\x02\x01"
    assert I24(0x010203).to_bytes("big") == b"\x01\x02\x03"
    assert I24(-1).to_bytes("little") == b"\xff\xff\xff"
    assert U24(0xABCDEF).to_bytes("big") == b"\xab\xcd\xef"
    assert I24.from_bytes(b"\x01\x02\x03", "little") == I24(0x030201)
    assert I24.from_bytes(b"\xff\xff\xff", "little") == I24(-1)
    assert U24.from_bytes(b"\x01\x02\x03", "big") == U24(0x010203)


def test_native_byte_order_matches_sys():
    import sys

    assert I24(0x010203).to_bytes() == I24(0x010203).to_bytes(sys.byteorder)
    assert U24(0x010203).to_bytes() == U24(0x010203).to_bytes(sys.byteorder)


@pytest.mark.parametrize("cls", [I24, U24])
@pytest.mark.parametrize("raw", [b"", b"\x01\x02", b"\x01\x02\x03\x04"])
def test_from_bytes_wrong_length(cls, raw):
    with pytest.raises(ValueError):
        cls.from_bytes(raw, "little")


@pytest.mark.parametrize("cls", [I24, U24])
def test_bad_byteorder(cls):
    with pytest.raises(ValueError):
        cls(1).to_bytes("middle")
    with pytest.raises(ValueError):
        cls.from_bytes(b"\x00\x00\x00", "middle")


@pytest.mark.parametrize("cls", [I24, U24])
def test_from_bytes_rejects_lists(cls):
    with pytest.raises(TypeError):
        cls.from_bytes([1, 2, 3], "little")


# Rounding and misc protocols


@pytest.mark.parametrize("cls", [I24, U24])
def test_rounding_hooks_return_self(cls):
    x = cls(7)
    assert math.floor(x) == x
    assert math.ceil(x) == x
    assert math.trunc(x) == x


@pytest.mark.parametrize("cls", [I24, U24])
def test_as_integer_ratio(cls):
    assert cls(7).as_integer_ratio() == (7, 1)


def test_numpy_object_array_holds_values():
    np = pytest.importorskip("numpy")
    arr = np.array([I24(1), I24(2)])
    assert arr.dtype == object
    assert arr[0] + arr[1] == I24(3)
    assert arr.max() == I24(2)
