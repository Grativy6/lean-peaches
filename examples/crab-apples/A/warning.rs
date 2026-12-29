// Pair consecutive weights into single Pascal entries. All limbs are base 2^32.
use std::io::{self, BufRead};

#[derive(Clone)]
struct Count(Vec<u32>);
impl Count {
    fn num(v: u32) -> Self {
        Self(vec![v])
    }
    fn mul(&mut self, z: u32) {
        let mut carry = 0u64;
        for a in &mut self.0 {
            carry += u64::from(*a) * u64::from(z);
            *a = carry as u32;
            carry >>= 32;
        }
        if carry != 0 {
            self.0.push(carry as u32)
        }
    }
    fn divide(&mut self, z: u32) -> u32 {
        let mut r = 0u64;
        for a in self.0.iter_mut().rev() {
            r = (r << 32) + u64::from(*a);
            *a = (r / u64::from(z)) as u32;
            r %= u64::from(z);
        }
        while self.0.len() > 1 && self.0.last() == Some(&0) {
            self.0.pop();
        }
        r as u32
    }
    fn add(&mut self, x: &Self) {
        self.0.resize(self.0.len().max(x.0.len()), 0);
        let mut c = 0u64;
        for (i, d) in self.0.iter_mut().enumerate() {
            c += u64::from(*d) + u64::from(*x.0.get(i).unwrap_or(&0));
            *d = c as u32;
            c >>= 32;
        }
        if c != 0 {
            self.0.push(c as u32)
        }
    }
    fn single(&self) -> bool {
        self.0.iter().map(|d| d.count_ones()).sum::<u32>() == 1
    }
    fn bits(&self) -> u32 {
        self.0.len() as u32 * 32 - self.0.last().unwrap().leading_zeros()
    }
    fn width(&self) -> u32 {
        self.bits() - u32::from(self.single())
    }
    fn first_difference(&self, b: &Self) -> i32 {
        for j in 0..self.0.len().max(b.0.len()) {
            let x = self.0.get(j).unwrap_or(&0) ^ b.0.get(j).unwrap_or(&0);
            if x != 0 {
                return (32 * j as i32) + x.trailing_zeros() as i32;
            }
        }
        -1
    }
    fn small(&self) -> u128 {
        assert!(self.0.len() <= 4);
        self.0
            .iter()
            .rev()
            .fold(0, |r, &d| (r << 32) + u128::from(d))
    }
    fn decimal(&self) -> String {
        let mut x = self.clone();
        let mut chunks = vec![];
        while x.bits() > 0 {
            chunks.push(x.divide(1_000_000_000))
        }
        let mut s = chunks.pop().unwrap().to_string();
        while let Some(d) = chunks.pop() {
            s.push_str(&format!("{d:09}"))
        }
        s
    }
}

fn total(n: u32, k: u32) -> Count {
    let mut term = Count::num(1);
    let mut s = Count::num(1 - k % 2);
    for j in 1..=k.min(n + 1) {
        term.mul(n + 2 - j);
        assert_eq!(term.divide(j), 0);
        if (k - j) % 2 == 0 {
            s.add(&term)
        }
    }
    s
}

fn roster(k: u32) -> Vec<u32> {
    let bound = if k == 11 { 332640 } else { 360360 };
    let mut rows = vec![];
    for d in (1..).take_while(|x| x * x <= bound) {
        if bound % d != 0 {
            continue;
        }
        for f in [d, bound / d] {
            if f > 2 * k + 1 {
                rows.push(f - 1)
            }
        }
    }
    rows.sort_unstable();
    rows.dedup();
    rows
}
fn main() {
    let id: u32 = std::env::args().nth(1).unwrap().parse().unwrap();
    let candidates = if id == 77 || id == 79 {
        roster(id - 66)
    } else {
        vec![]
    };
    for line in io::stdin().lock().lines() {
        let q: Vec<u32> = line
            .unwrap()
            .split_whitespace()
            .map(|s| s.parse().unwrap())
            .collect();
        match id {
            8 => {
                let [d, i, x, y]: [u32; 4] = q.try_into().unwrap();
                let k = 8 * d + 1;
                // i*C(d,i) equals d*C(d-1,i-1).
                let c = (1..=i).fold(1, |r, j| r * (d + 1 - j) / j) * i;
                let predicted = 3 + (x ^ y).trailing_zeros() - c.trailing_zeros();
                let mut a = total(8 * x - 1, k);
                a.mul(y);
                let mut b = total(8 * y - 1, k);
                b.mul(x);
                let hit = |n| u8::from(total(n, k).single());
                println!(
                    "{} {} {} {} {}",
                    predicted,
                    a.first_difference(&b),
                    hit(2 * k),
                    hit(2 * k + 1),
                    hit(2 * k + 2)
                );
            }
            76 => {
                let n = q[0];
                let s = total(n, 10);
                let hit = u32::from(n > 10 && s.single());
                println!(
                    "{} {} {} {} {}",
                    s.small(),
                    s.width(),
                    s.width() + hit,
                    hit,
                    s.bits()
                );
            }
            77 | 79 => {
                let n = candidates[q[0] as usize];
                let s = total(n, id - 66);
                let hit = u32::from(s.single());
                if id == 77 {
                    println!(
                        "{} {} {} {} {} {}",
                        n,
                        332640 / (n + 1),
                        s.decimal(),
                        s.width(),
                        s.bits(),
                        hit
                    );
                } else {
                    let z = s.first_difference(&Count::num(1 << 26));
                    println!(
                        "{} {} {} {} {} {}",
                        n,
                        s.decimal(),
                        z,
                        u8::from(z < 0 || z >= 11),
                        u8::from(z < 0 || z >= 12),
                        hit
                    );
                }
            }
            78 => {
                let k = q[0];
                let n = q[1];
                let s = total(n, k);
                let twice = 2 * s.small();
                let cube = 1u128 << n;
                println!(
                    "{} {} {} {} {}",
                    s.small(),
                    twice.saturating_sub(cube),
                    cube.saturating_sub(twice),
                    s.width(),
                    s.bits()
                );
            }
            80 => {
                let k = q[0];
                let n = q[1];
                let s = total(n, k);
                let c = if k == 13 { 45045u128 } else { 840 };
                let m = u128::from(n) + 1;
                let r = (s.small() % m) * c % m;
                let deleted = (r + m - c % m) % m;
                println!(
                    "{} {} {} {} {} {}",
                    c,
                    s.small(),
                    r,
                    deleted,
                    s.width(),
                    s.width() + u32::from(n > k && s.single())
                );
            }
            _ => panic!("unknown study"),
        }
    }
}
