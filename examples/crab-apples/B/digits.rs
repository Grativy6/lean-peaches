//! Unsigned integers modulo 2^(64*N). The caller supplies a precision
//! argument. All wraparound here is intentional, including for negatives.
use std::ops::{Add, Mul, Shl, Shr, Sub};
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Word<const N: usize>(pub [u64; N]);
impl<const N: usize> Word<N> {
    pub fn new(x: u64) -> Self {
        let mut a = Self([0; N]);
        a.0[0] = x;
        a
    }
    pub fn low(self, d: usize) -> Self {
        assert!(d <= 64 * N);
        (self << (64 * N - d)) >> (64 * N - d)
    }
    pub fn order(self) -> usize {
        for i in 0..N {
            if self.0[i] != 0 {
                return 64 * i + self.0[i].trailing_zeros() as usize;
            }
        }
        64 * N
    }
    pub fn inv(self) -> Self {
        assert_eq!(self.order(), 0);
        let mut x = Self::new(1);
        let mut bits = 1;
        while bits < 64 * N {
            x = x * (Self::new(2) - self * x);
            bits *= 2
        }
        x
    }
    pub fn rem(self, d: u64) -> u64 {
        self.0.iter().rev().fold(0, |r, &v| {
            (((r as u128) << 64 | v as u128) % d as u128) as u64
        })
    }
    pub fn less(self, other: Self) -> bool {
        self.0.iter().rev().cmp(other.0.iter().rev()).is_lt()
    }
}
impl<const N: usize> Add for Word<N> {
    type Output = Self;
    fn add(mut self, b: Self) -> Self {
        let mut carry = 0u128;
        for i in 0..N {
            let t = self.0[i] as u128 + b.0[i] as u128 + carry;
            self.0[i] = t as u64;
            carry = t >> 64
        }
        self
    }
}
impl<const N: usize> Sub for Word<N> {
    type Output = Self;
    fn sub(mut self, b: Self) -> Self {
        let mut borrow = 0i128;
        for i in 0..N {
            let t = self.0[i] as i128 - b.0[i] as i128 + borrow;
            self.0[i] = t as u64;
            borrow = t >> 64
        }
        self
    }
}
impl<const N: usize> Mul for Word<N> {
    type Output = Self;
    fn mul(self, b: Self) -> Self {
        let mut a = Self::new(0);
        for i in 0..N {
            if self.0[i] == 0 {
                continue;
            }
            let mut carry = 0u128;
            for j in 0..N - i {
                let t = (self.0[i] as u128) * (b.0[j] as u128) + carry + a.0[i + j] as u128;
                a.0[i + j] = t as u64;
                carry = t >> 64
            }
        }
        a
    }
}
impl<const N: usize> Shl<usize> for Word<N> {
    type Output = Self;
    fn shl(self, d: usize) -> Self {
        let mut a = Self::new(0);
        for i in d / 64..N {
            let j = i - d / 64;
            a.0[i] = self.0[j] << (d % 64);
            if j > 0 && d % 64 != 0 {
                a.0[i] |= self.0[j - 1] >> (64 - d % 64)
            }
        }
        a
    }
}
impl<const N: usize> Shr<usize> for Word<N> {
    type Output = Self;
    fn shr(self, d: usize) -> Self {
        let mut a = Self::new(0);
        for i in d / 64..N {
            a.0[i - d / 64] = self.0[i] >> (d % 64);
            if i + 1 < N && d % 64 != 0 {
                a.0[i - d / 64] |= self.0[i + 1] << (64 - d % 64)
            }
        }
        a
    }
}
