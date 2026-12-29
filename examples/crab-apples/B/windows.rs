use std::sync::OnceLock;
fn flips(p: u32) -> Vec<u128> {
    let h = if p == 4 { 13 } else { 2 * p + 6 };
    let mut replies = vec![];
    let mut yes = 0;
    for x in 0..(1usize << h) {
        let v = x >> (h - 9);
        let mut open = x % 2 == 1 && matches!(v,128..=132 | 256..=265 | 384..=397);
        let zero = |a, b| (x >> (h + 1 - b)) & ((1usize << (b + 1 - a)) - 1) == 0;
        open |= zero(5u32, 13u32);
        for j in 5..=p {
            open |= zero(j + 1, 2 * j + 6)
        }
        replies.push(!open);
        yes += (!open) as u128;
    }
    let mut v = vec![h as u128, yes];
    for j in 0..h {
        v.push(
            replies
                .iter()
                .enumerate()
                .filter(|(x, y)| x & (1 << j) == 0 && replies[x ^ (1 << j)] != **y)
                .count() as u128,
        );
    }
    v
}
const PAIRS: [(u32, usize); 32] = [
    (56, 0),
    (106, 1),
    (156, 0),
    (205, 1),
    (263, 0),
    (350, 1),
    (477, 0),
    (666, 0),
    (949, 0),
    (1370, 0),
    (2001, 1),
    (2942, 1),
    (4350, 0),
    (6462, 0),
    (9626, 1),
    (14371, 1),
    (21483, 0),
    (32153, 1),
    (48153, 1),
    (72148, 0),
    (108140, 0),
    (162123, 1),
    (243099, 0),
    (364558, 0),
    (546743, 0),
    (820020, 1),
    (1229931, 0),
    (1844798, 1),
    (2767093, 0),
    (4150535, 1),
    (6225695, 1),
    (8388609, 0),
];
fn sweep() -> [[u128; 2]; 65] {
    let mut fail = [[12582827u128; 2]; 65];
    let mut first = 0;
    let mut end = 0;
    for m in 64u32..=12582826 {
        let p = m.ilog2();
        let lo = (m - 58).min((2 * m + 7 * p + 17) / 3);
        let hi = m - p;
        let pos = |i: usize| PAIRS[i / 2].0 + (i % 2) as u32;
        while first < 64 && pos(first) < lo {
            first += 1
        }
        while end < 64 && pos(end) < hi {
            end += 1
        }
        let mut seen = [None, None];
        let mut many = [false, false];
        for j in first..end {
            let c = PAIRS[j / 2].1 ^ (j % 2);
            many[c] |= seen[c].is_some();
            seen[c] = Some(j);
        }
        for c in 0..2 {
            if many[c] {
                continue;
            }
            if let Some(j) = seen[c] {
                fail[j][c] = fail[j][c].min(m as u128)
            } else {
                for row in &mut fail {
                    row[c] = row[c].min(m as u128)
                }
            }
        }
    }
    fail
}
fn solve(study: u32, q: &[u128]) -> Vec<u128> {
    let m = q[0];
    let p = m.max(1).ilog2() as u128;
    match study {
        126 => {
            let old = m - 3 * p - 10;
            let best = (old + 1).max((old + 4).min((1u128 << (p + 1)).saturating_sub(m + 1)));
            vec![old, best, best - old]
        }
        127 => {
            let t = q[1];
            let b = 1u128 << (m - p);
            let window = t > b && t % 2 != 0 && t - b < (1u128 << (m + p - (1 << p)));
            vec![
                p,
                (t <= b) as u128,
                (t <= 1u128 << (1u128 << p)) as u128,
                window as u128,
            ]
        }
        131 => {
            let r = q[2];
            let mut ans = vec![0];
            for s in q[1] + 2 * r..p {
                for z in s + 2 + 2 * r..=p {
                    if (1 << s) + 2 * r < z + s {
                        ans[0] += 1;
                        ans.extend([s, z])
                    }
                }
            }
            ans
        }
        136 => flips(p as u32),
        138 => {
            let (mut depth, mut b, mut bright, mut slots) = (1u128, 7u128, 127u128, 128u128);
            while b <= p {
                let size = 1u128 << (depth + 9);
                slots *= size;
                bright *= size - 1;
                if b == 112 {
                    depth += 1;
                    break;
                }
                b = (1 << b) - b - depth - 8;
                depth += 1
            }
            vec![depth, bright, slots, 65536 * bright - 64897 * slots]
        }
        140 => {
            let j = q[1];
            let mut y = 1u128;
            let mut deficit = 1;
            let md = 1000003;
            for i in 0..=m {
                if i != j {
                    y = y * ((1u128 << j) + md - (1u128 << i)) % md;
                    deficit += j.saturating_sub(i);
                }
            }
            vec![(1u128 << (m + 1)) - 1 - (1u128 << j), 1, y, deficit]
        }
        144 => {
            static MAP: OnceLock<[[u128; 2]; 65]> = OnceLock::new();
            MAP.get_or_init(sweep)[m as usize].to_vec()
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
