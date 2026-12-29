pub mod digits;
use digits::Word;
use std::sync::OnceLock;
const FACT: u64 = 20922789888000;
fn sum<const N: usize>(n: Word<N>) -> Word<N> {
    let mut val = Word::new(1);
    let mut fact = 1;
    for i in (0..16).rev() {
        fact *= i + 1;
        val = val * (n - Word::new(i)) + Word::new(fact);
    }
    let mut rem = 0;
    for a in val.0.iter_mut().rev() {
        let t = (rem << 64) | *a as u128;
        *a = (t / FACT as u128) as u64;
        rem = t % FACT as u128;
    }
    assert_eq!(rem, 0);
    val
}
fn pop<const N: usize>(n: Word<N>) -> u64 {
    n.0.iter().map(|a| a.count_ones() as u64).sum()
}
fn prime(p: u64) -> bool {
    p > 1 && (2..).take_while(|i| i * i <= p).all(|i| p % i > 0)
}
fn power(mut n: u64, mut k: u64, p: u64) -> u64 {
    let mut ans = 1;
    while k != 0 {
        if k % 2 == 1 {
            ans = ans * n % p
        }
        k /= 2;
        n = n * n % p
    }
    ans
}
fn present(p: u64, needed: u64) -> u64 {
    let mut row = [1u64; 17];
    for _ in 0..p {
        if row[16] == needed {
            return 1;
        }
        for i in (1..=16).rev() {
            row[i] = (row[i] + row[i - 1]) % p
        }
    }
    0
}
fn digits(s: &str, p: u64) -> u64 {
    s.chars()
        .fold(0, |a, c| (a * 16 + c.to_digit(16).unwrap() as u64) % p)
}
fn prefix(raw: &str) -> [u64; 4] {
    type Wide = Word<68>;
    let n = raw.bytes().fold(Wide::new(0), |a, c| {
        a * Wide::new(10) + Wide::new((c - b'0') as u64)
    });
    let s = sum(n);
    let diff = s - (Wide::new(1) << 4200);
    let top = diff
        .0
        .iter()
        .rev()
        .map(|x| x.leading_zeros() as u64)
        .take_while(|&x| x == 64)
        .sum::<u64>();
    let left = top + diff.0[67 - (top / 64) as usize].leading_zeros() as u64 - 152;
    let ok = (17..83)
        .filter(|&p| prime(p) && s.rem(p) == power(2, 4200, p))
        .count();
    [left, s.order() as u64, ok as u64, s.rem(83)]
}
fn solve(study: u32, q: &[u64]) -> Vec<u64> {
    let x = q[0];
    match study {
        137 => {
            let s = sum(Word::<4>::new(x));
            let need = (s - Word::new(1)).rem(x + 1);
            let fee = (1..=1680)
                .filter(|t| 1680 % t == 0)
                .find(|t| need * t % (x + 1) == 0)
                .unwrap();
            let r = x % 16;
            vec![
                r,
                matches!(r, 1 | 7 | 9 | 15) as u64,
                matches!(r, 1 | 13) as u64,
                (r == 1) as u64,
                fee,
                (pop(s) == 1) as u64,
            ]
        }
        139 => {
            let n = if x == 0 {
                33
            } else {
                let t = (1u64..12871)
                    .step_by(2)
                    .find(|i| (33 + (i << 36)) % 6435 == 1)
                    .unwrap();
                33 + ((t + 12870 * (x - 1)) << 36)
            };
            vec![n, n & 15, n % 6435, n % 3, pop(sum(Word::<18>::new(n)))]
        }
        141 => {
            // Table16.seed33, doors 1,2,3,10.
            let mut fixed = vec![];
            let mut dynamic = vec![];
            let mut mask = 0u64;
            for a in [68719476769u64, 34993570882, 32599907459, 101161025546] {
                let digit = |j: u64| (a / (1 << j)) % 2;
                let label = digit(x) + 2 * digit(q[1]);
                fixed.push(label);
                mask |= 1 << label;
                dynamic.push(match a % 16 {
                    1 => 1,
                    2 => 0,
                    3 => 3,
                    10 => 2,
                    _ => panic!(),
                });
            }
            let mut out = vec![mask.count_ones() as u64];
            out.extend(fixed);
            out.extend(dynamic);
            out
        }
        147 => {
            static DATA: OnceLock<Vec<(usize, u64, [u64; 4])>> = OnceLock::new();
            let rows = DATA.get_or_init(|| {
                include_str!("split.in")
                    .lines()
                    .enumerate()
                    .map(|(j, s)| {
                        let r: Vec<_> = s.split_whitespace().collect();
                        (j, r[0].parse().unwrap(), prefix(r[3]))
                    })
                    .collect()
            });
            let &(j, _, [a, b, c, d]) = rows.iter().rev().find(|r| r.1 <= x).unwrap();
            static FIXED: OnceLock<[u64; 4]> = OnceLock::new();
            let [h,t,passed,y]=*FIXED.get_or_init(||prefix("71270956347639663183344833735945298490015588005028887247722737190794347750096912"));
            assert_eq!((passed, y), (16, 49));
            vec![
                j as u64,
                a,
                b,
                c,
                d,
                (x + a >= 184 && x <= b) as u64,
                (x + a >= 185 && x <= b) as u64,
                (x <= 166 && x + h >= 166 && x <= t) as u64,
                present(83, power(2, 4200, 83)),
            ]
        }
        149 => {
            let p = q[1];
            assert!(prime(p) && p > 16);
            let (n, b) = include_str!("turns.in")
                .lines()
                .nth(x as usize)
                .unwrap()
                .split_once(' ')
                .unwrap();
            let r = digits(n, p);
            let mut t = 1;
            let mut f = 1;
            for i in (0..16).rev() {
                f = f * (i + 1) % p;
                t = (t * (r + p - i) + f) % p;
            }
            let c = t * power(f, p - 2, p) % p;
            let y = power(2, digits(b, p - 1), p);
            let mut out = vec![c, y, (c == y) as u64];
            if p == [11503, 163, 1621][x as usize] {
                out.push(present(p, y));
                // Use the three actual exponents independently of their low labels.
                for sample in include_str!("turns.in").lines() {
                    let exp = digits(sample.split_once(' ').unwrap().1, 11502);
                    out.push(present(11503, power(2, exp, 11503)));
                }
            } else {
                out.push(2)
            }
            out
        }
        _ => panic!(),
    }
}
fn main() {
    use std::io::{self, BufRead, Write};
    let study: u32 = std::env::args().nth(1).unwrap().parse().unwrap();
    let mut out = io::BufWriter::new(io::stdout().lock());
    for line in io::stdin().lock().lines() {
        let q: Vec<u64> = line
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
