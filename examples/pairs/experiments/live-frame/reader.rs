//! Count verdict changes by completing the reserved question from both
//! endpoints. Price just the still live terminal grids, rather than actions
//! in a search. A printed column is the only clock until a local reply.
use std::collections::BTreeMap;
use std::io::{self, Write};
type Mask = usize;
type Out = io::BufWriter<io::Stdout>;
fn send(w: &mut Out, row: [Mask; 14]) {
    for (i, n) in row.iter().enumerate() {
        if i != 0 {
            write!(w, " ").unwrap()
        }
        write!(w, "{}", n).unwrap()
    }
    writeln!(w).unwrap()
}
const MENU: [usize; 3] = [71, 163, 147];
fn one(x: Mask) -> Mask {
    x & x.wrapping_neg()
}
fn len(x: Mask) -> usize {
    x.count_ones() as usize
}
fn word(s: &str) -> Mask {
    assert_eq!(s.len(), 21);
    s.as_bytes().iter().rev().fold(0, |x, b| {
        2 * x
            + match b {
                b'1' => 1,
                b'0' => 0,
                _ => panic!("calendar"),
            }
    })
}
const BLOCK: Mask = 7 << 13;
const HEAD: Mask = (1 << 13) - 1;
const TAIL: Mask = 3 << 19;

#[derive(Default, Clone, Copy)]
struct Future {
    possible: Mask,
    pass: Mask,
    reject: Mask,
}
type World = BTreeMap<Mask, Future>;
fn books(w: &mut Out, guests: &[Mask]) -> BTreeMap<Mask, World> {
    let mut index = BTreeMap::<Mask, World>::new();
    for album in 0usize..1 << 21 {
        if len(album) != 7 {
            continue;
        }
        let mut r = [0; 14];
        r[1] = album;
        for (i, row) in guests.iter().enumerate() {
            if row & album == 0 {
                r[6 + i / 64] |= 1 << (i % 64);
                r[13] += 1
            }
        }
        send(w, r);
        if album & BLOCK == 0 {
            continue;
        }
        let focus = one(album & BLOCK);
        let before = HEAD & album;
        let tail = (album ^ focus) ^ before;
        let f = index.entry(before).or_default().entry(tail).or_default();
        f.possible |= focus >> 13;
        if r[13] == 0 {
            f.pass |= focus >> 13
        }
    }
    for worlds in index.values_mut() {
        for f in worlds.values_mut() {
            // Test each guest against the incompatible completions of THIS suffix.
            for (j, &g) in MENU.iter().enumerate() {
                let yes = (guests[g - 1] >> 13) & 7;
                let no = f.possible ^ f.pass;
                if (yes & f.pass != 0 && yes & no != 0) || (!yes & f.pass != 0 && !yes & no != 0) {
                    f.reject |= 1 << j
                }
            }
        }
    }
    index
}
// Number of equal records after the held date, first with dates visible,
// then with the original seven published answers only.
fn common(mut a: Mask, mut b: Mask, cols: &[Mask; 21]) -> (usize, usize) {
    let mut raw = 0;
    let mut printed = 0;
    let mut agree = true;
    while a != 0 {
        let x = a.trailing_zeros() as usize;
        let y = b.trailing_zeros() as usize;
        if cols[x] != cols[y] {
            break;
        }
        printed += 1;
        agree &= x == y;
        if agree {
            raw += 1
        }
        a ^= 1 << x;
        b ^= 1 << y;
    }
    (raw, printed)
}
fn delay(tail: Mask, worlds: &World, cols: &[Mask; 21]) -> (usize, usize, usize) {
    let mut raw_fail = [0; 3];
    let mut paper_fail = [0; 3];
    let mut during = [0; 3];
    let n = len(tail);
    for (&other, f) in worlds {
        if f.reject == 0 {
            continue;
        }
        let (same, printed) = common(tail, other, cols);
        for k in 0..3 {
            if f.reject & (1 << k) == 0 {
                continue;
            }
            raw_fail[k] = raw_fail[k].max(same + 1);
            paper_fail[k] = paper_fail[k].max(if printed == n { 8 } else { printed + 1 });
            // At the decision step this column's public pattern has arrived, and
            // the worker can have obtained local replies only on earlier columns.
            during[k] = during[k].max(if printed == same { same + 1 } else { same + 2 });
        }
    }
    (
        *raw_fail.iter().min().unwrap(),
        *during.iter().min().unwrap(),
        *paper_fail.iter().min().unwrap(),
    )
}
fn grid(v: &[Mask]) -> (usize, usize, usize) {
    // Rows record two Boolean verdicts as a two-bit mask.
    let mut repeated = 0;
    for &r in v {
        repeated |= 1 << r
    }
    let cols = (0..2)
        .filter(|j| v.iter().any(|r| (r >> j) & 1 == 1) && v.iter().any(|r| (r >> j) & 1 == 0))
        .count()
        * v.len();
    let rows = if len(repeated) > 2 {
        99
    } else {
        2 * v.iter().filter(|r| **r == 1 || **r == 2).count()
    };
    (rows, cols, rows.min(cols))
}
fn twins(v: &[Mask]) -> usize {
    (1..3)
        .map(|i| grid(&v[..i]).2 + grid(&v[i..]).2)
        .min()
        .unwrap()
}
// All grid rows are represented in their printed order. Preserve the
// identities of outcomes still ambiguous after the first local question.
fn grid_sets(v: &[Mask], positions: &[usize]) -> (usize, usize) {
    let (row, col, price) = grid(v);
    let mut by_row = 0;
    let mut by_col = 0;
    for (i, &r) in v.iter().enumerate() {
        if r == 1 || r == 2 {
            by_row |= 3 << (positions[i] * 2)
        }
        for j in 0..2 {
            if v.iter().any(|s| (r ^ s) & (1 << j) != 0) {
                by_col |= 1 << (positions[i] * 2 + j)
            }
        }
    }
    if row != price {
        (by_col, by_col)
    } else if col != price {
        (by_row, by_row)
    } else {
        (by_row & by_col, by_row | by_col)
    }
}
fn twin_sets(v: &[Mask]) -> (usize, usize) {
    let ix = [0, 1, 2];
    let mut lo = 63;
    let mut hi = 0;
    for i in 1..3 {
        if grid(&v[..i]).2 + grid(&v[i..]).2 != twins(v) {
            continue;
        }
        let (l1, h1) = grid_sets(&v[..i], &ix[..i]);
        let (l2, h2) = grid_sets(&v[i..], &ix[i..]);
        lo &= l1 | l2;
        hi |= h1 | h2;
    }
    (lo, hi)
}
fn mark(set: &mut [Mask; 14], vary: usize, possible: usize, x: usize) {
    let b = x >> 13;
    if vary != 0 {
        set[6 + b / 64] |= 1 << (b % 64)
    }
    if possible != 0 {
        set[10 + b / 64] |= 1 << (b % 64)
    }
}
fn mark_table(set: &mut [Mask; 14], bits: (Mask, Mask), names: [Mask; 3]) {
    for i in 0..6 {
        let z = names[i / 2] | (1 << (19 + i % 2));
        mark(set, bits.0 & (1 << i), bits.1 & (1 << i), z);
    }
}
fn process(w: &mut Out, f: Mask, worlds: &World, cols: &[Mask; 21]) {
    let mut all = 0;
    let mut known_single = 0;
    for (&s, d) in worlds {
        all |= d.reject;
        if s & BLOCK == 0 {
            known_single |= d.reject
        }
    }
    let mut burst = 0;
    let mut service = 0;
    for (&t, d) in worlds {
        let (x, y, z) = delay(t, worlds, cols);
        burst = burst.max(x);
        service = service.max(y);
        send(
            w,
            [
                1,
                f,
                t,
                0,
                0,
                0,
                d.possible,
                d.pass,
                d.reject,
                x,
                y,
                z,
                all,
                known_single,
            ],
        );
    }
    // Only a terminal ambiguous column can force the extra answer.
    let mut who = [0; 14];
    who[0] = 4;
    who[1] = f;
    let mut preview = 0;
    let mut single = 0;
    let mut double = 0;
    let mut early = 0;
    if all == 7 {
        for (&s, d) in worlds {
            if s & BLOCK != 0 || s & TAIL != 1 << 19 {
                continue;
            }
            let other = worlds[&(s ^ TAIL)];
            let v = [0, 1, 2].map(|i| (d.pass >> i) & 1 | ((other.pass >> i) & 1) << 1);
            let cost = grid(&v).2;
            if d.reject | other.reject == 7 {
                preview += cost
            }
            let prefix = s & !TAIL;
            let mut conflict = 0;
            for (&next, q) in worlds {
                if next & prefix == prefix && next ^ prefix > prefix {
                    conflict |= q.reject
                }
            }
            if conflict == 7 {
                single += cost;
                mark_table(
                    &mut who,
                    grid_sets(&v, &[0, 1, 2]),
                    [prefix | 1 << 13, prefix | 1 << 14, prefix | 1 << 15],
                );
            }
        }
        match len(f) {
            5 => {
                // F and G are both in the triple block. Either frame query can
                // separate an outer pair. Only the inner pair can force two late.
                let x = worlds[&(1 << 14)].pass & 1;
                let y = worlds[&(1 << 15)].pass;
                if x == ((y >> 1) & 1) && x != y & 1 {
                    double = 2;
                    for m in [3, 5, 6] {
                        mark(&mut who, (m == 5) as usize, 1, m << 13)
                    }
                }
            }
            4 => {
                let mut v = [0; 3];
                for (z, t) in [1 << 19, 1 << 20].into_iter().enumerate() {
                    let x = worlds[&(t | 1 << 14)].pass;
                    let y = worlds[&(t | 1 << 15)].pass;
                    v[0] |= (x & 1) << z;
                    v[1] |= (y & 1) << z;
                    v[2] |= ((y >> 1) & 1) << z
                }
                early = twins(&v);
                mark_table(&mut who, twin_sets(&v), [3 << 13, 5 << 13, 6 << 13])
            }
            _ => (),
        }
    }
    send(w, who);
    let total = single + double + early;
    // The same local lower bound applies with unlimited pending frames.
    send(
        w,
        [
            2, f, 0, 0, 0, 0, burst, service, total, total, preview, single, double, early,
        ],
    )
}
fn main() {
    let guests: Vec<Mask> = include_str!("visits.txt").lines().map(word).collect();
    assert_eq!(guests.len(), 442);
    let mut cols = [0; 21];
    for &g in &[26, 5, 304, 4, 13, 16, 12] {
        for (t, z) in cols.iter_mut().enumerate() {
            *z = *z * 2 + ((guests[g - 1] >> t) & 1)
        }
    }
    let mut w = io::BufWriter::new(io::stdout());
    let all = books(&mut w, &guests);
    for (&f, q) in &all {
        process(&mut w, f, q, &cols)
    }
    for u in 0..64 {
        let g = [u & 3, (u >> 2) & 3, u >> 4];
        let d = twins(&g);
        for mask in 0..8 {
            let x: Vec<_> = (0..3)
                .filter(|&i| mask & (1 << i) != 0)
                .map(|i| g[i])
                .collect();
            let (r, c, v) = grid(&x);
            send(&mut w, [3, u, mask, 0, 0, 0, r, c, v, d, 0, 0, 0, 0])
        }
    }
}
