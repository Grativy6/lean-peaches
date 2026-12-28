//! Roster by guest. Enumerate chosen dates with a bit mask and count losses
//! that require disjoint calls. No external crates or Python results.
use std::collections::{BTreeMap, HashMap};
use std::io::{self, Write};
type N = usize;
type W = io::BufWriter<io::Stdout>;
type Lost = [N; 7];
fn emit(w: &mut W, row: [N; 14]) {
    for (i, n) in row.iter().enumerate() {
        if i > 0 {
            write!(w, " ").unwrap()
        }
        write!(w, "{}", n).unwrap()
    }
    writeln!(w).unwrap()
}
fn dates(line: &str) -> N {
    assert_eq!(line.len(), 21);
    line.bytes().rev().fold(0, |v, d| {
        v * 2
            + match d {
                b'1' => 1,
                b'0' => 0,
                _ => panic!("day"),
            }
    })
}
fn bit(x: N, k: N) -> N {
    (x >> k) & 1
}
fn pattern(x: N) -> N {
    // Compare all time pairs left unresolved by the supplied panel.
    let mut r = 0;
    for (j, (a, b)) in [(4, 5), (11, 12), (14, 15), (14, 16), (15, 16), (20, 21)]
        .into_iter()
        .enumerate()
    {
        r |= (bit(x, a - 1) ^ bit(x, b - 1)) << j;
    }
    r
}
#[derive(Clone)]
struct Day {
    t: [N; 7],
    lost: Lost,
}
fn row(mask: N, t: &[N; 7]) -> N {
    t.iter()
        .enumerate()
        .fold(0, |r, (i, k)| r | (bit(mask, *k) << i))
}
fn winners(w: &mut W, roster: &[N]) -> BTreeMap<N, Vec<Day>> {
    let mut all = BTreeMap::<N, Vec<Day>>::new();
    for mask in 0usize..1 << 21 {
        if mask.count_ones() != 7 {
            continue;
        }
        let mut t = [0; 7];
        let mut trial = mask;
        let mut rep = 0;
        for (j, v) in t.iter_mut().enumerate() {
            *v = trial.trailing_zeros() as N;
            trial &= trial - 1;
            for (i, g) in [26, 5, 304, 4, 13, 16, 12].iter().enumerate() {
                rep |= bit(roster[g - 1], *v) << (7 * j + i);
            }
        }
        let mut loss = [0; 7];
        let mut miss = 0;
        for (i, k) in roster.iter().enumerate() {
            if mask & k == 0 {
                miss += 1;
                loss[i / 64] |= 1 << (i % 64)
            }
        }
        let mut rec = [0; 14];
        rec[1] = mask;
        rec[2] = rep;
        rec[6..13].copy_from_slice(&loss);
        rec[13] = miss;
        emit(w, rec);
        all.entry(rep).or_default().push(Day { t, lost: loss });
    }
    all
}
// A vertex represents one losing album. Two vertices conflict when there
// is a single guest whose answer could separate BOTH losses from wins.
struct Packing {
    intersects: Vec<N>,
    memo: HashMap<N, N>,
}
impl Packing {
    fn start(q: &[Day]) -> Self {
        let mut a = vec![0; q.len()];
        for i in 0..q.len() {
            for j in 0..q.len() {
                if (0..7).any(|z| q[i].lost[z] & q[j].lost[z] != 0) {
                    a[i] |= 1 << j
                }
            }
        }
        Self {
            intersects: a,
            memo: HashMap::new(),
        }
    }
    fn take(&mut self, pool: N) -> N {
        if pool == 0 {
            return 0;
        }
        if let Some(z) = self.memo.get(&pool) {
            return *z;
        }
        let i = pool.trailing_zeros() as N;
        let left = pool & (pool - 1);
        let mut best = 1 + self.take(left & !self.intersects[i]);
        if left & self.intersects[i] != 0 {
            best = best.max(self.take(left))
        }
        self.memo.insert(pool, best);
        best
    }
}
fn refine(q: &[Day], probe: N, wins: N, dp: &mut Packing) -> [N; 6] {
    let mut which = [usize::MAX; 128];
    let mut bins = [0; 24];
    let mut count = 0;
    for (i, d) in q.iter().enumerate() {
        let k = row(probe, &d.t);
        if which[k] == usize::MAX {
            which[k] = count;
            count += 1
        }
        bins[which[k]] |= 1 << i;
    }
    let mut union = 0;
    let mut biggest = 0;
    let mut mix = 0;
    let mut prices = [0; 2];
    for (i, b) in bins.iter().take(count).enumerate() {
        if b & wins == 0 {
            continue;
        }
        let losing = b & !wins;
        union |= losing;
        let price = dp.take(losing);
        assert!(price < 16);
        prices[i / 16] |= price << (4 * (i % 16));
        biggest = biggest.max(price);
        mix += (price > 0) as N;
    }
    [dp.take(union), biggest, count, prices[0], prices[1], mix]
}
fn blocked(q: &[Day], j: N, roster: &[N]) -> u128 {
    // For each winner, reject questions that cannot distinguish a losing
    // alternative differing only here. Merge rejections sharing a known past.
    let mut bad = vec![0; q.len()];
    for (i, x) in q.iter().enumerate() {
        if x.lost != [0; 7] {
            continue;
        }
        for y in q {
            if y.lost == [0; 7] || !(0..7).all(|k| k == j || x.t[k] == y.t[k]) {
                continue;
            }
            for (z, g) in [71, 147, 163].iter().enumerate() {
                if bit(roster[g - 1], x.t[j]) == bit(roster[g - 1], y.t[j]) {
                    bad[i] |= 1 << z
                }
            }
        }
    }
    let mut fail = 0u128;
    for prior in 0..128 {
        let mut impossible = false;
        for (i, a) in q.iter().enumerate() {
            if bad[i] == 0 {
                continue;
            }
            let mut excluded = bad[i];
            for (m, b) in q.iter().enumerate() {
                if bad[m] == 0 || m == i {
                    continue;
                }
                if (0..7).all(|k| j == k || bit(prior, k) == 0 || a.t[k] == b.t[k]) {
                    excluded |= bad[m]
                }
            }
            if excluded == 7 {
                impossible = true;
                break;
            }
        }
        if impossible {
            fail |= 1u128 << prior
        }
    }
    fail
}
fn minimal(v: u128) -> Vec<N> {
    (1..128)
        .filter(|k| {
            let prior = 127 ^ k;
            (v >> prior) & 1 != 0
                && (0..7).all(|i| bit(*k, i) == 0 || v >> (prior | (1 << i)) & 1 == 0)
        })
        .collect()
}
fn orders(
    w: &mut W,
    rules: &BTreeMap<(N, u128), N>,
    remaining: N,
    prefix: N,
    inversions: N,
    g: N,
    cost: N,
) {
    if remaining == 0 {
        emit(
            w,
            [
                3,
                prefix,
                0,
                0,
                0,
                0,
                cost,
                (cost == 0) as N,
                inversions,
                g,
                0,
                0,
                0,
                0,
            ],
        );
        return;
    }
    let mut prior = 0usize;
    if prefix > 0 {
        let mut key = prefix;
        while key != 0 {
            prior |= 1 << ((key % 10) - 1);
            key /= 10
        }
    }
    let pos = prior.count_ones() as N;
    for i in 0..7 {
        if bit(prior, i) == 0 {
            let loss: N = rules
                .iter()
                .filter(|((p, r), _)| *p == i && r >> prior & 1 != 0)
                .map(|(_, v)| *v)
                .sum();
            let next = prefix * 10 + i + 1;
            let before = inversions + (prior >> (i + 1)).count_ones() as N;
            let place = if i == 6 { pos } else { g };
            orders(w, rules, remaining - 1, next, before, place, cost + loss)
        }
    }
}
fn main() {
    let roster: Vec<N> = include_str!("visits.txt").lines().map(dates).collect();
    assert_eq!(roster.len(), 442);
    let mut out = io::BufWriter::new(io::stdout());
    let w = &mut out;
    let mut classes = BTreeMap::<N, Vec<N>>::new();
    for (i, &v) in roster.iter().enumerate() {
        classes.entry(pattern(v)).or_default().push(i + 1);
        emit(w, [4, i + 1, 0, 0, 0, 0, pattern(v), v, 0, 0, 0, 0, 0, 0]);
    }
    let groups = winners(w, &roster);
    let mut rules = BTreeMap::new();
    for (rep, q) in groups {
        let mut winners = 0usize;
        let mut total = 0;
        for (i, d) in q.iter().enumerate() {
            if d.lost == [0; 7] {
                winners |= 1 << i;
                total += 1
            }
        }
        let mut rec = [1, rep, 0, 0, 0, 0, q.len(), total, 0, 0, 0, 0, 0, 0];
        if total > 0 && total < q.len() {
            let mut p = Packing::start(&q);
            let base = p.take(((1 << q.len()) - 1) ^ winners);
            rec[8] = base;
            rec[9] = base;
            rec[10] = base;
            for (&k, v) in &classes {
                let [a, b, num, lo, hi, mixed] = refine(&q, roster[v[0] - 1], winners, &mut p);
                rec[9] = rec[9].min(a);
                rec[10] = rec[10].min(b);
                if a == 0 {
                    rec[11] |= 1 << k
                }
                emit(
                    w,
                    [2, rep, k, 0, 0, 0, v[0], v.len(), a, b, num, lo, hi, mixed],
                )
            }
            let special = |x: &&N| (13..=15).contains(*x);
            if q[0].t.iter().filter(special).count() == 1 {
                let j = q[0].t.iter().position(|x| special(&x)).unwrap();
                let mask = blocked(&q, j, &roster);
                rec[12] = mask as N;
                rec[13] = (mask >> 64) as N;
                if mask != 0 {
                    *rules.entry((j, mask)).or_insert(0) += 1
                }
            } else {
                assert!(rec[11] != 0)
            }
        }
        emit(w, rec);
    }
    for (&(j, test), &freq) in &rules {
        let sets = minimal(test);
        let word = sets.iter().enumerate().map(|(i, k)| k << (7 * i)).sum();
        emit(w, [5, j, word, 0, 0, 0, freq, sets.len(), 0, 0, 0, 0, 0, 0]);
    }
    orders(w, &rules, 7, 0, 0, 0, 0)
}
