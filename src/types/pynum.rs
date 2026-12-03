//! Operand handling shared by the Python numeric protocol of `PyI24` and `PyU24`.
//!
//! Binary operators work on `i128` so that mixing a 24-bit value with any plain Python `int`
//! cannot overflow the intermediate result. A Python `int` outside the `i64` range is clamped to
//! the `i64` limits: the clamp keeps its sign and a magnitude far outside the 24-bit range, which
//! is all the operators and comparisons need to give the right answer.

extern crate std;

use pyo3::{
    exceptions::{PyOverflowError, PyZeroDivisionError},
    prelude::*,
    types::PyInt,
};

/// A binary operator that returns the same type as its operands.
#[derive(Clone, Copy)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    FloorDiv,
    Mod,
    And,
    Or,
    Xor,
}

impl BinOp {
    /// The operation's name as it appears in an overflow message.
    pub const fn noun(self) -> &'static str {
        match self {
            Self::Add => "addition",
            Self::Sub => "subtraction",
            Self::Mul => "multiplication",
            Self::FloorDiv => "floor division",
            Self::Mod => "modulo",
            Self::And => "bitwise AND",
            Self::Or => "bitwise OR",
            Self::Xor => "bitwise XOR",
        }
    }

    /// Applies the operator with Python's integer semantics: `//` rounds towards negative
    /// infinity and `%` takes the sign of the divisor.
    pub fn apply(self, lhs: i128, rhs: i128) -> PyResult<i128> {
        Ok(match self {
            Self::Add => lhs + rhs,
            Self::Sub => lhs - rhs,
            Self::Mul => lhs * rhs,
            Self::FloorDiv => {
                check_divisor(rhs)?;
                let quotient = lhs / rhs;
                if lhs % rhs != 0 && (lhs < 0) != (rhs < 0) {
                    quotient - 1
                } else {
                    quotient
                }
            }
            Self::Mod => {
                check_divisor(rhs)?;
                let remainder = lhs % rhs;
                if remainder != 0 && (remainder < 0) != (rhs < 0) {
                    remainder + rhs
                } else {
                    remainder
                }
            }
            Self::And => lhs & rhs,
            Self::Or => lhs | rhs,
            Self::Xor => lhs ^ rhs,
        })
    }
}

fn check_divisor(rhs: i128) -> PyResult<()> {
    if rhs == 0 {
        Err(PyZeroDivisionError::new_err("division by zero"))
    } else {
        Ok(())
    }
}

/// Divides as Python's `/` does.
pub fn true_divide(lhs: i128, rhs: i128) -> PyResult<f64> {
    check_divisor(rhs)?;
    Ok(lhs as f64 / rhs as f64)
}

/// Reads a plain Python `int` (including `bool`), or returns `None` for any other object.
pub fn int_operand(obj: &Bound<'_, PyAny>) -> PyResult<Option<i128>> {
    let Ok(int) = obj.cast::<PyInt>() else {
        return Ok(None);
    };
    Ok(Some(match int.extract::<i64>() {
        Ok(value) => i128::from(value),
        Err(_) if int.lt(0)? => i128::from(i64::MIN),
        Err(_) => i128::from(i64::MAX),
    }))
}

/// Rounds to `ndigits` decimal places as `int.__round__` does, with ties going to the even
/// neighbour. Zero or more digits leave an integer unchanged.
pub const fn round_to_digits(value: i128, ndigits: i128) -> i128 {
    if ndigits >= 0 {
        return value;
    }
    // Every 24-bit value is below 10^9, so rounding to a larger power of ten gives 0.
    if ndigits < -9 {
        return 0;
    }
    let unit = 10i128.pow((-ndigits) as u32);
    let quotient = value.div_euclid(unit);
    let remainder = value.rem_euclid(unit);
    let rounded = if 2 * remainder > unit || (2 * remainder == unit && quotient % 2 != 0) {
        quotient + 1
    } else {
        quotient
    };
    rounded * unit
}

/// The error for a result outside the range of `type_name`.
pub fn overflow(type_name: &str, noun: &str) -> PyErr {
    PyOverflowError::new_err(std::format!("{type_name} {noun} overflow"))
}

#[cfg(test)]
mod tests {
    use super::{BinOp, round_to_digits};

    #[test]
    fn floor_division_and_modulo_follow_python() {
        for lhs in -9i128..=9 {
            for rhs in (-4i128..=4).filter(|&r| r != 0) {
                let q = BinOp::FloorDiv.apply(lhs, rhs).expect("non-zero divisor");
                let r = BinOp::Mod.apply(lhs, rhs).expect("non-zero divisor");
                assert_eq!(q * rhs + r, lhs, "{lhs} {rhs}");
                assert!(r == 0 || (r < 0) == (rhs < 0), "{lhs} {rhs}");
                assert!(r.abs() < rhs.abs(), "{lhs} {rhs}");
            }
        }
        assert_eq!(BinOp::FloorDiv.apply(-7, 2).expect("ok"), -4);
        assert_eq!(BinOp::Mod.apply(-7, 2).expect("ok"), 1);
        assert_eq!(BinOp::Mod.apply(7, -2).expect("ok"), -1);
    }

    #[test]
    fn division_by_zero_is_an_error() {
        assert!(BinOp::FloorDiv.apply(1, 0).is_err());
        assert!(BinOp::Mod.apply(1, 0).is_err());
    }

    #[test]
    fn rounding_matches_int_round() {
        assert_eq!(round_to_digits(1234, -2), 1200);
        assert_eq!(round_to_digits(1250, -2), 1200);
        assert_eq!(round_to_digits(1350, -2), 1400);
        assert_eq!(round_to_digits(-15, -1), -20);
        assert_eq!(round_to_digits(-25, -1), -20);
        assert_eq!(round_to_digits(-1234, -2), -1200);
        assert_eq!(round_to_digits(5, -1), 0);
        assert_eq!(round_to_digits(1234, 0), 1234);
        assert_eq!(round_to_digits(1234, 5), 1234);
        assert_eq!(round_to_digits(8_388_607, -10), 0);
    }
}
