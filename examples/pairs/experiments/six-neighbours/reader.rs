//! Start at a family. For each possible set of holes a nonempty family
//! admits only centres within one flip of its first row on the visible bits.
use std::io::{self, Write};
fn number(y: usize, holes: usize, n: usize) -> usize {
    let mut z = 1;
    for i in 0..n {
        z += 3usize.pow(i as u32) * if (holes >> i) & 1 == 1 { 2 } else { y >> i & 1 }
    }
    z
}
fn valid(visible: usize, y: usize, rows: &[usize], mut m: usize) -> bool {
    while m != 0 {
        let i = m.trailing_zeros() as usize;
        if ((rows[i] ^ y) & visible).count_ones() > 1 {
            return false;
        }
        m &= m - 1
    }
    true
}
fn answers(n: usize, e: u32, rows: &[usize], m: usize) -> (usize, usize, usize) {
    let all = (1 << n) - 1;
    let mut c = 0;
    let mut first = usize::MAX;
    let mut sum = 0;
    for holes in 0usize..=all {
        if holes.count_ones() > e {
            continue;
        }
        let visible = all ^ holes;
        let mut save = |y: usize| {
            if valid(visible, y, rows, m) {
                let f = number(y, holes, n);
                c += 1;
                first = first.min(f);
                sum += f
            }
        };
        if m == 0 {
            for y in 0..=all {
                if y & holes == 0 {
                    save(y)
                }
            }
        } else {
            let base = rows[m.trailing_zeros() as usize] & visible;
            save(base);
            let mut bits = visible;
            while bits > 0 {
                save(base ^ (1 << bits.trailing_zeros()));
                bits &= bits - 1
            }
        }
    }
    (c, if c == 0 { 0 } else { first }, sum)
}
fn main() -> io::Result<()> {
    let mut out = io::BufWriter::new(io::stdout().lock());
    let domains: [(usize, u32, Vec<usize>); 8] = [
        (3, 1, (0..8).collect()),
        (4, 1, (0..16).collect()),
        (7, 1, vec![5, 7, 9, 11, 13, 15, 17, 19, 23, 90]),
        (4, 2, (0..16).collect()),
        (5, 3, (0usize..32).filter(|x| x.count_ones() == 2).collect()),
        (0, 1, vec![0]),
        (1, 1, vec![0, 1]),
        (2, 1, vec![0, 1, 2, 3]),
    ];
    for (k, (n, e, v)) in domains.iter().enumerate() {
        let size = 1usize << v.len();
        let mut minimal = Vec::<usize>::new();
        let mut families: Vec<usize> = (0..size).collect();
        families.sort_unstable_by_key(|m| (m.count_ones(), *m));
        for m in families {
            let (c, first, total) = answers(*n, *e, v, m);
            let bad = if c > 0 {
                0
            } else if let Some(q) = minimal.iter().find(|q| (**q & m) == **q) {
                *q
            } else {
                minimal.push(m);
                m
            };
            writeln!(
                out,
                "{k} {m} {c} {first} {total} {} {bad}",
                bad.count_ones()
            )?
        }
    }
    out.flush()
}
