use std::io::{self, BufRead};
const ROWS: [u64; 21] = [
    38, 39, 41, 43, 44, 47, 69, 71, 76, 77, 79, 135, 139, 142, 143, 194, 263, 271, 272, 527, 1039,
];

fn period(q: u64) -> u64 {
    let mut y = 2 % q;
    let mut d = 1;
    while y != 1 % q {
        assert!(d < q);
        y = 2 * y % q;
        d += 1
    }
    d
}
fn clocks(q: &[u64]) -> Vec<i64> {
    let ds: Vec<_> = q.iter().map(|&x| period(x)).collect();
    let mut out: Vec<i64> = ds.iter().map(|&d| d as i64).collect();
    for n in ROWS {
        let mut fail = false;
        for a in 0..3 {
            for b in 0..a {
                let (x, y) = (n % q[a], n % q[b]);
                if x <= 17 && y <= 17 {
                    fail |= !(0..ds[b]).any(|t| (x + t * ds[a]) % ds[b] == y % ds[b]);
                }
            }
        }
        out.push(fail as i64);
    }
    out
}
fn screens(q: &[u64]) -> Vec<i64> {
    let m = q[0] * q[1];
    let mut live: Vec<u64> = (0..q[1])
        .flat_map(|j| {
            (0..q[0].min(33))
                .filter(|&r| r <= 16 || r == 32)
                .map(move |r| j * q[0] + r)
        })
        .collect();
    let mut out = vec![m as i64, live.len() as i64];
    for &p in &q[2..] {
        let mut sums = [1u64; 17];
        let mut seen = vec![false; p as usize];
        for _ in 0..p {
            seen[sums[16] as usize] = true;
            for j in (1..=16).rev() {
                sums[j] = (sums[j] + sums[j - 1]) % p;
            }
        }
        let mut ok = vec![];
        let mut x = 1;
        loop {
            ok.push(seen[x as usize]);
            x = 2 * x % p;
            if x == 1 {
                break;
            }
            assert!(ok.len() <= p as usize);
        }
        assert_eq!(m % ok.len() as u64, 0);
        live.retain(|b| ok[(b % ok.len() as u64) as usize]);
        out.extend([
            ok.len() as i64,
            ok.iter().filter(|&&x| x).count() as i64,
            live.len() as i64,
        ]);
    }
    out.extend(live.iter().map(|&r| r as i64));
    out
}
fn divisor_set(n: u64) -> i64 {
    if n == 0 {
        return (1i64 << 33) - 4;
    }
    let mut mask = 0;
    for i in (1..).take_while(|x| x * x <= n) {
        if n % i == 0 {
            for p in [i, n / i] {
                if p > 1 {
                    mask |= 1 << p;
                }
            }
        }
    }
    mask
}
fn panel(mask: u64) -> Vec<i64> {
    let words: [u16; 15] = std::array::from_fn(|j| 3u16.rotate_right(j as u32) & mask as u16);
    let mut clash = vec![-1, -1];
    let mut size = 0;
    for i in 0..15 {
        if !words[..i].contains(&words[i]) {
            size += 1
        }
        if clash[0] == -1 {
            for j in i + 1..15 {
                if words[i] == words[j] {
                    clash = vec![15 + i as i64, 15 + j as i64];
                    break;
                }
            }
        }
    }
    vec![size, clash[0], clash[1]]
}
fn bill(q: &[u64]) -> Vec<i64> {
    let x = q[0];
    let mut digits = 0;
    let mut rent = 0;
    let mut previous = 0;
    loop {
        digits += 1;
        let n = q[1..]
            .iter()
            .filter(|&&y| y != x && (x ^ y) % (1 << digits) == 0)
            .count() as i64;
        if n == 0 {
            break;
        }
        previous = n;
        rent += n;
    }
    vec![rent, digits, (rent + digits - 134).max(0), previous]
}
fn block(x: u64) -> Vec<i64> {
    let s = x * x;
    let t = 42 * 17 * 2972620476u64;
    if 295 * s < t || 293 * s > t {
        return vec![0, -1, -1, -1];
    }
    for i in 0..17 {
        for j in 0..17 {
            if x == 84822 + i + 17 * j {
                return vec![1, i as i64, j as i64, (i + 17 * j) as i64];
            }
        }
    }
    unreachable!()
}
fn main() {
    let study = std::env::args().nth(1).unwrap().parse::<u32>().unwrap();
    for line in io::stdin().lock().lines() {
        let q: Vec<u64> = line
            .unwrap()
            .split_whitespace()
            .map(|s| s.parse().unwrap())
            .collect();
        let out = match study {
            90 => {
                let r = q[1];
                let t = q[0];
                let s = t / r;
                let a = t % r;
                let v = (1 + s).pow((r - a) as u32) * (s + 2).pow(a as u32);
                vec![v as i64, s as i64, i64::from(v >= 101)]
            }
            97 => panel(q[0]),
            98 => clocks(&q),
            121 => bill(&q),
            135 => block(q[0]),
            143 => screens(&q),
            145 => {
                let x = divisor_set(q[0]);
                let y = divisor_set(q[1]);
                let d = x ^ y;
                vec![
                    x,
                    y,
                    d,
                    if d.count_ones() == 1 {
                        d.ilog2() as i64
                    } else {
                        -1
                    },
                ]
            }
            _ => unreachable!(),
        };
        println!(
            "{}",
            out.iter().map(i64::to_string).collect::<Vec<_>>().join(" ")
        );
    }
}
