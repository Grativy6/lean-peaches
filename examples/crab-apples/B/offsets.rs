pub mod digits;
use digits::Word;
use std::sync::OnceLock;
type W = Word<18>;
const C: u64 = 206538059723;
fn num(x: u64) -> W {
    W::new(x)
}
// Newton iteration for the inverse square root of -a/b.
fn complete(a: u64, b: u64) -> W {
    let d = num(a) * num(b).inv();
    let mut x = num(1);
    for _ in 0..11 {
        x = (x * (num(3) + d * x * x)) >> 1;
    }
    assert!((num(a) * x * x + num(b)).order() >= 520);
    x
}
fn nearest(x: W, bits: usize) -> W {
    let a = x.low(bits);
    let b = (num(1) << bits) - a;
    if a.less(b) {
        a
    } else {
        b
    }
}
fn price(m: usize, u: W) -> usize {
    // Direct binomial terms. Track powers of two separately so only
    // odd parts are inverted. For 19 the large factor is known exactly.
    let z = ((u * num(5).inv()).low(512)) << (m + 17);
    let k = num(1) + (((num(1) << (m - 4)) + u) << m);
    let a = num(19) + z;
    assert!(a.less(k));
    let (mut total, mut unit, mut cost) = (num(0), num(1), 0usize);
    for j in 0..=4 * m - 2 {
        let e = num(j as u64);
        if j != 0 {
            let t = k + num(1) - e;
            let (r, s) = (t.order(), e.order());
            cost = cost + 1 + r - s;
            unit = unit * (t >> r) * (e >> s).inv();
        }
        let d = a - e;
        let v = d.order();
        assert!(cost >= v && v <= m + 17);
        if cost - v < 2 * m {
            let term = (unit * (d >> v).inv()) << (cost - v);
            total = if j % 2 == 0 {
                total + term
            } else {
                total - term
            };
        }
    }
    assert!(total.order() < 2 * m);
    total.order()
}
fn solve(study: u32, q: &[u128]) -> Vec<u128> {
    let m = q[0] as usize;
    match study {
        129 => {
            static VALUE: OnceLock<W> = OnceLock::new();
            let u = nearest(*VALUE.get_or_init(|| complete(C, 765765)), m - 13);
            assert!((num(C) * u * u + num(765765)).order() >= m - 12);
            let small = (num(524268) * u).less(num(20) << (m - 4));
            let whole = small && u.rem(5) == 0;
            let mut v = vec![
                small as u128,
                whole as u128,
                if whole { price(m, u) as u128 } else { 0 },
            ];
            v.extend(u.0[..8].iter().map(|&x| x as u128));
            v
        }
        132 => {
            static SEVEN: OnceLock<W> = OnceLock::new();
            let u = nearest(*SEVEN.get_or_init(|| complete(449, 15)), m - 2);
            if !(u * num(15)).less(num(1) << (m - 2)) {
                return vec![0];
            }
            let y = num(201601) * u + (num(339113) << (m - 2));
            let h = (num(449) * y * y + num(15 * 201601 * 201601)).order();
            assert!(h < 1152 && h + 1 >= m);
            let mut v = vec![1, (h + 1 - m) as u128, (h >= 2 * m - 4) as u128];
            v.extend(u.0[..8].iter().map(|&x| x as u128));
            v
        }
        134 => {
            let j = q[0];
            let e = q[1];
            let mut mask = 0;
            for (idx, d) in [9u128, 25, 11, 61, 73, 7, 109, 13, 151].iter().enumerate() {
                let pow = (0..e).fold(1, |x, _| 4 * x % d);
                let target = ((114997626769 + 201601 * j) * pow) % d;
                if (0..*d).any(|v| (v * v + 1357782735) % d == target) {
                    mask |= 1 << idx
                }
            }
            vec![(j % 1024 == 79) as u128, mask]
        }
        142 => {
            // Explore every surviving residue in the binary tree, including
            // nonunits at level one. Truncate squares in the 128-bit ring.
            let b = 1u128 << (m - 6);
            let mut roots = vec![0u128];
            for j in 0..m - 5 {
                let mut next = vec![];
                for r in roots {
                    for x in [r, r + (1 << j)] {
                        if (x
                            .wrapping_mul(x)
                            .wrapping_mul(16368508691)
                            .wrapping_add(45045))
                            & ((2 << j) - 1)
                            == 0
                        {
                            next.push(x)
                        }
                    }
                }
                roots = next;
            }
            roots.retain(|&x| x >= b);
            roots.sort_unstable();
            let [a, c]: [u128; 2] = roots.try_into().unwrap();
            let hi = m - m.ilog2() as usize;
            let mask = (1u128 << hi) - 1;
            let (x, y) = (a & mask, c & mask);
            vec![
                a,
                c,
                x,
                y,
                if x >> (hi - 1) != 0 { a } else { c },
                if y >> (hi - 1) != 0 { c } else { a },
            ]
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
