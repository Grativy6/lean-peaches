use std::io::{self, BufRead};

// k! S_k(a-1) is a sum of falling products for odd k. Wrapping retains
// the low 64 bits, well above 25+15 and 30+11 respectively.
fn scaled(a: u64, k: u64) -> u64 {
    let mut falling = 1u64;
    let mut sum = 0u64;
    for j in 1..=k {
        if j > a {
            break;
        }
        falling = falling.wrapping_mul(a + 1 - j);
        if j % 2 == 1 {
            sum = sum.wrapping_add(falling.wrapping_mul((j + 1..=k).product()));
        }
    }
    let v = (1..=k).map(u64::trailing_zeros).sum::<u32>();
    assert_eq!(sum % (1 << v), 0);
    sum >> v
}
fn pairs(k: u64, n: u64) -> u128 {
    let mut term = 1u128;
    let mut s = u128::from(k % 2 == 0);
    for j in 1..=k.min(n + 1) {
        term = term * u128::from(n + 2 - j) / u128::from(j);
        if (k - j) % 2 == 0 {
            s += term;
        }
    }
    s
}
fn missing(k: u64) -> u64 {
    let mut left = 2 * (k + 1);
    let mut answer = 1;
    for p in 2..=left {
        if left % p != 0 {
            continue;
        }
        let mut supply = k;
        while left % p == 0 {
            left /= p;
            supply /= p;
            if supply == 0 {
                answer *= p;
            }
        }
    }
    answer
}
fn count(k: u64, n: u64) -> u64 {
    match k {
        2 => 1 + n * (n + 1) / 2,
        3 => (n * n * n + 5 * n + 6) / 6,
        _ => unreachable!(),
    }
}
fn jump(k: u64, u: u64) -> Vec<u64> {
    let b = count(k, u).next_power_of_two().ilog2();
    let mut answer = 0;
    let mut landing = 0;
    for n in (u..=if k == 2 { 90 } else { 23 }).rev() {
        let a = count(k, n);
        if a.trailing_zeros() >= b {
            landing = n
        }
        if a.is_power_of_two() {
            answer = n
        }
    }
    assert!(answer >= u && landing >= u);
    let a = count(k, landing);
    vec![u64::from(b), landing, a, a.is_power_of_two() as u64, answer]
}
fn table() -> Vec<u64> {
    let mut pascal = [0; 19];
    pascal[0] = 1;
    let mut out = Vec::new();
    for _ in 0..8192 {
        out.push(pascal.iter().sum::<u64>() & 511);
        for i in (1..=18).rev() {
            pascal[i] = (pascal[i] + pascal[i - 1]) & 511;
        }
    }
    out
}
fn main() {
    let study: u32 = std::env::args().nth(1).unwrap().parse().unwrap();
    let digits = if study == 85 { table() } else { vec![] };
    for line in io::stdin().lock().lines() {
        let q: Vec<u64> = line
            .unwrap()
            .split_whitespace()
            .map(|s| s.parse().unwrap())
            .collect();
        match study {
            9 => {
                let x = q[1];
                let t = scaled(16 * x, 17);
                println!(
                    "{} {} {} {}",
                    t & ((1 << 25) - 1),
                    t.trailing_zeros().min(25),
                    u8::from(x > 1 && x <= 765765),
                    u8::from(x != 1 && 765765 % x == 0)
                );
            }
            10 => {
                let b = q[0];
                if let Some(x) = (65..=45045).step_by(128).find(|x| b * x == 45045) {
                    let v = scaled(16 * x, 15).trailing_zeros();
                    println!("{x} {} {} {}", 16 * x - 1, v.min(30), u8::from(v >= 30));
                } else {
                    println!("-1 -1 -1 0")
                }
            }
            81 => {
                let k = q[0];
                let n = q[1];
                let s = pairs(k, n);
                println!(
                    "{s} {} {}",
                    u8::from(k < n && s.count_ones() == 1),
                    u8::from(n <= 3 * (k + 1))
                );
            }
            82 => {
                let k = q[0];
                let m = missing(k);
                println!(
                    "{} {m} {} {}",
                    2 * k + 2,
                    u8::from(q[1] % m == 0),
                    u8::from((k + 1).is_power_of_two())
                );
            }
            83 => println!(
                "{}",
                jump(q[0], q[1])
                    .iter()
                    .map(u64::to_string)
                    .collect::<Vec<_>>()
                    .join(" ")
            ),
            84 => {
                let a = [0, 1, 2, 3].map(|j| count(3, q[1] + (j << q[0])));
                let z = a.map(u64::trailing_zeros);
                for t in a {
                    print!("{} {} ", t.trailing_zeros(), u8::from(t.is_power_of_two()))
                }
                println!(
                    "{}",
                    u8::from(z[0] == z[1] && (z[0] != z[2] || z[0] != z[3]))
                );
            }
            85 => {
                let v = digits[q[0] as usize];
                println!("{} {}", v, v.trailing_zeros().min(9));
            }
            86 => {
                let k = q[0];
                let d = 1u64 << q[1];
                let h = q[2];
                let n = if k == 2 { 90 } else { 23 };
                let a = count(k, n);
                let b = count(k, n + 2 * d);
                println!(
                    "{} {} {} {} {}",
                    2 + (n / d).min(h.div_ceil(d)),
                    a % d,
                    b % d,
                    u8::from(a.is_power_of_two()),
                    u8::from(b.is_power_of_two())
                );
            }
            _ => unreachable!(),
        }
    }
}
