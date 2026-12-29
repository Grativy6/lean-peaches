pub mod digits;
pub mod series;
use digits::Word;
use series::Series;
use std::collections::BTreeSet;
use std::sync::OnceLock;
type Wide = Word<8>;
fn count(k: u64, n: u64) -> Wide {
    let mut w = Wide::new(1);
    let mut sum = w;
    for j in 1..=k.min(n) {
        w = w * Wide::new(n + 1 - j);
        let mut rem = 0;
        for a in w.0.iter_mut().rev() {
            let t = rem << 64 | *a as u128;
            rem = t % (j as u128);
            *a = (t / (j as u128)) as u64;
        }
        assert_eq!(rem, 0);
        sum = sum + w;
    }
    sum
}
fn full(x: Wide) -> bool {
    x.0.iter().map(|t| t.count_ones()).sum::<u32>() == 1
}
fn labels(k: usize) -> Vec<Vec<u128>> {
    // Odd units of successive binomial terms. Reduce modulo 2^128
    // only after storing each power of two separately.
    let inv: Vec<_> = (1..=k as u128)
        .map(|j| {
            let x = j >> j.trailing_zeros();
            let mut y = 1u128;
            for _ in 0..7 {
                y = y.wrapping_mul(2u128.wrapping_sub(x.wrapping_mul(y)))
            }
            (j, j.trailing_zeros(), y)
        })
        .collect();
    let zeros = |n: u128| {
        let (mut val, mut unit, mut sum) = (0, 1u128, 1u128);
        for &(j, s, v) in &inv {
            if n < j {
                break;
            }
            let t = n + 1 - j;
            let r = t.trailing_zeros();
            val = val + r - s;
            unit = unit.wrapping_mul(t >> r).wrapping_mul(v);
            sum = sum.wrapping_add(unit.checked_shl(val).unwrap_or(0));
        }
        sum.trailing_zeros() as usize
    };
    let mut stride = 1u128 << k.ilog2();
    let mut sets = vec![(0..stride).collect::<Vec<_>>()];
    for j in 1..=2 * k {
        let mut more = vec![];
        for &x in &sets[j - 1] {
            for t in [x, x + stride] {
                if zeros(t) >= j {
                    more.push(t)
                }
            }
        }
        sets.push(more);
        stride *= 2;
    }
    sets
}
fn layer(k: usize, d: usize) -> &'static [u128] {
    static ALL: [OnceLock<Vec<Vec<u128>>>; 4] = [const { OnceLock::new() }; 4];
    let ix = match k {
        16 => 0,
        18 => 1,
        20 => 2,
        46 => 3,
        _ => panic!(),
    };
    &ALL[ix].get_or_init(|| labels(k))[d]
}
fn bits(r: usize, j: usize, d: usize) -> Vec<u128> {
    let raw = include_str!("tapes.hex").lines().nth(r).unwrap();
    let tag = [85457u32, 20105][j];
    let mut first = 8285;
    let mut matches = 0;
    let mut whole = 0;
    let mut x = 0u32;
    let mut index = raw.len() * 4;
    for c in raw.chars() {
        let v = c.to_digit(16).unwrap();
        for b in (0..4).rev() {
            index -= 1;
            if index >= 8285 {
                continue;
            }
            x = (x << 1) | ((v >> b) & 1);
            let mask = (1u32 << d.min(8285 - index)) - 1;
            if (x ^ tag) & mask == 0 {
                first = index;
                matches += 1;
                whole += (index + d <= 8285) as u128
            }
        }
    }
    vec![first as u128, matches + 1, whole]
}
fn solve(study: u32, q: &[u128]) -> Vec<u128> {
    let k = q[0];
    match study {
        101 => {
            let n = q[1] as u64;
            let y = k as u64;
            let v = count(y, n);
            let size = y - Series::new(y).gap(y);
            let mut out = vec![
                (n > y && full(v)) as u128,
                size as u128,
                1 + ((y % 2 == 0) as u128) * size as u128,
            ];
            for m in [131071, 524287, 8191] {
                let r = n % m;
                out.extend([r as u128, count(y, r).rem(m) as u128]);
            }
            out
        }
        102 => bits(k as usize, q[1] as usize, q[2] as usize),
        106 | 107 => {
            let (a, d, mask) = if study == 106 {
                (k as usize, 2 * k as usize, 255)
            } else {
                (46, k as usize, 511)
            };
            let raw = layer(a, d);
            let tags: BTreeSet<_> = raw.iter().map(|x| x & mask).collect();
            let m = if study == 106 { q[1] } else { 255 };
            let reduced: BTreeSet<_> = tags.iter().map(|x| x & m).collect();
            let mut v = if study == 106 {
                vec![
                    tags.len() as u128,
                    reduced.len() as u128,
                    (tags.len() == reduced.len()) as u128,
                ]
            } else {
                vec![raw.len() as u128, reduced.len() as u128, tags.len() as u128]
            };
            v.extend(tags);
            v
        }
        108 => {
            let x = count(16, k as u64);
            let u = k.ilog2() as u128;
            let h = x.order() as u128;
            vec![
                k & 15,
                u,
                h,
                full(x) as u128,
                (h >= 10 * u) as u128,
                (10 * h >= 99 * u) as u128,
            ]
        }
        128 => {
            let a = 3 * k + 4;
            let mut out = vec![a];
            for c in [70368744177664, 58905625000000] {
                // Binary search for the first n with c*n > k*k.
                let mut lo = 0;
                let mut hi = 1;
                while c * hi <= k * k {
                    hi *= 2
                }
                while hi - lo > 1 {
                    let t = (lo + hi) / 2;
                    if c * t <= k * k {
                        lo = t
                    } else {
                        hi = t
                    }
                }
                out.push(hi);
            }
            out.extend([out[1].max(a), out[2].max(a)]);
            out
        }
        130 => {
            let c = k;
            let h = q[1];
            let (mut lo, mut hi) = (0u128, 1u128 << 63);
            while hi - lo > 1 {
                let t = (lo + hi) / 2;
                if (t * t / c + 1).ilog2() as u128 + 1 >= h {
                    hi = t
                } else {
                    lo = t
                }
            }
            vec![hi, lo * lo / c + 1, hi * hi / c + 1]
        }
        133 => {
            type U = Word<36>;
            let mut cost = U::new(17);
            for _ in 0..9 {
                cost = cost * cost
            }
            let mut s = 0u128;
            while 84 * (s + 9) <= k {
                s += 1
            }
            let ok = 1024 * s >= k + 2304
                || 1024 * s > k && cost.less(U::new(1) << ((1024 * s - k) as usize));
            vec![s, ok as u128]
        }
        _ => panic!(),
    }
}
fn main() {
    use std::io::{self, BufRead, Write};
    let study: u32 = std::env::args().nth(1).unwrap().parse().unwrap();
    let mut out = io::BufWriter::new(io::stdout().lock());
    for line in io::stdin().lock().lines() {
        let q: Vec<u128> = line
            .unwrap()
            .split_whitespace()
            .map(|t| t.parse().unwrap())
            .collect();
        let answer = solve(study, &q);
        writeln!(
            out,
            "{}",
            answer
                .iter()
                .map(|v| v.to_string())
                .collect::<Vec<_>>()
                .join(" ")
        )
        .unwrap();
    }
}
