//! Reconstruct the core and petals from the masks. Search fixed routes without the proof atlas.
//! The branch decisions see a single raw record, never the actual core.
use std::collections::BTreeMap;
use std::io::{self, Read, Write};
fn reject() -> ! {
    eprintln!("expected a 96-team census");
    std::process::exit(2)
}
fn interview(x: [u16; 4], teams: &[u16]) -> (u16, String, String) {
    if teams.len() == 1 {
        return (teams[0], "-".into(), "-".into());
    }
    let common = teams.iter().fold(2047u16, |m, c| m & c);
    let mut bits = String::new();
    let mut candidates = Vec::new();
    for &t in &teams[..4] {
        let yes = x[0] & (t ^ common) != 0;
        bits.push(if yes { '1' } else { '0' });
        if yes {
            candidates.push(t)
        }
    }
    if candidates.len() == 1 {
        candidates.push(teams[4])
    }
    assert_eq!(candidates.len(), 2);
    let yes = x[1] & (candidates[0] ^ common) != 0;
    bits.push(if yes { '1' } else { '0' });
    (candidates[if yes { 0 } else { 1 }], bits, "AAAAB".into())
}

// Independent decision-tree calculation. A state is a subset of 120 seatings.
// A query selects a subset of ten pair values for the scheduled speaker.
fn permutations(left: Vec<usize>) -> Vec<Vec<usize>> {
    if left.is_empty() {
        return vec![vec![]];
    }
    let mut out = Vec::new();
    for &k in &left {
        for mut tail in permutations(left.iter().copied().filter(|x| *x != k).collect()) {
            tail.insert(0, k);
            out.push(tail);
        }
    }
    out
}
fn count(s: u128) -> usize {
    let mut h = 0;
    for j in 0..5 {
        if (s >> (j * 24)) & 0xffffff != 0 {
            h += 1
        }
    }
    h
}
type Table = [[u128; 1024]; 4];
fn last(s: u128, seat: usize, q: &Table) -> bool {
    match count(s) {
        0 | 1 => true,
        2 => (0..10).all(|e| count(s & q[seat][1 << e]) < 2),
        _ => false,
    }
}
fn two(s: u128, r: &[usize], q: &Table) -> bool {
    if count(s) > 4 {
        return false;
    }
    // Complementing a question only exchanges its child subtrees.
    for &a in &q[r[2]][..512] {
        if last(s & a, r[3], q) && last(s & !a, r[3], q) {
            return true;
        }
    }
    false
}

fn search() {
    let edges: Vec<_> = (0..5)
        .flat_map(|a| (a + 1..5).map(move |b| (a, b)))
        .collect();
    let edge = |i: usize, j: usize| {
        edges
            .iter()
            .position(|&p| p == (i.min(j), i.max(j)))
            .unwrap()
    };
    let perm = permutations((0..5).collect());
    let mut q = [[0u128; 1024]; 4];
    for (w, p) in perm.iter().enumerate() {
        for s in 0..4 {
            q[s][1 << edge(p[0], p[1 + s])] |= 1 << w;
        }
    }
    for seat in &mut q {
        for t in 1usize..1024 {
            let low = 1 << t.trailing_zeros();
            seat[t] = seat[t ^ low] | seat[low]
        }
        assert_eq!(seat[1023], (1u128 << 120) - 1);
    }
    // One first reply always leaves five pair values. Only their isomorphism type matters.
    let mut types = std::collections::BTreeSet::new();
    for m in 0usize..1024 {
        if m.count_ones() != 5 {
            continue;
        }
        let key = perm
            .iter()
            .map(|p| {
                edges.iter().enumerate().fold(0usize, |z, (i, &(a, b))| {
                    if m >> i & 1 == 1 {
                        z | 1 << edge(p[a], p[b])
                    } else {
                        z
                    }
                })
            })
            .min()
            .unwrap();
        types.insert(key);
    }
    assert_eq!(types.len(), 6);
    let mut routes = std::collections::BTreeSet::new();
    for w in 0usize..256 {
        let mut ids = Vec::new();
        let mut r = vec![];
        for j in 0..4 {
            let seat = (w >> (2 * j)) & 3;
            if !ids.contains(&seat) {
                ids.push(seat)
            }
            r.push(ids.iter().position(|&x| x == seat).unwrap());
        }
        routes.insert(r);
    }
    assert_eq!(routes.len(), 15);
    let mut wins = 0;
    for r in &routes {
        for &m in &types {
            let s = q[0][m];
            if q[r[1]][..512]
                .iter()
                .any(|&a| two(s & a, r, &q) && two(s & !a, r, &q))
            {
                wins += 1
            }
        }
    }
    assert_eq!(wins, 0);
    println!("Four slots | 256 schedules | 15 seat patterns | 6 five-edge shapes | 0 survivors");
}
fn main() {
    let mut raw = String::new();
    if io::stdin().take(4097).read_to_string(&mut raw).is_err() || raw.len() > 4096 {
        reject()
    }
    let mut pools = BTreeMap::<u16, Vec<u16>>::new();
    for line in raw.lines() {
        let pair: Vec<u16> = line
            .split_whitespace()
            .map(|s| s.parse::<u16>().unwrap_or_else(|_| reject()))
            .collect();
        if pair.len() != 2 {
            reject()
        }
        let (u, c) = (pair[0], pair[1]);
        if u >= 2048 || u.count_ones() != 8 || c.count_ones() != 4 || u & c != c {
            reject()
        }
        let list = pools.entry(u).or_default();
        if list.contains(&c) {
            reject()
        }
        list.push(c);
    }
    if pools.len() != 32 || pools.values().map(Vec::len).sum::<usize>() != 96 {
        reject()
    }
    for ts in pools.values_mut() {
        ts.sort_unstable();
        if ts.len() != 1
            && !(ts.len() == 5 && ts.iter().fold(2047u16, |m, c| m & c).count_ones() == 3)
        {
            reject()
        }
    }
    search();
    let mut out = io::BufWriter::new(io::stdout().lock());
    for (u, ts) in pools {
        for &c in &ts {
            let rs: Vec<_> = (0..11)
                .map(|i| 1u16 << i)
                .filter(|b| b & (u ^ c) != 0)
                .map(|b| b | c)
                .collect();
            for &a in &rs {
                for &b in &rs {
                    if b == a {
                        continue;
                    }
                    for &z in &rs {
                        if z == a || z == b {
                            continue;
                        }
                        let d = rs
                            .iter()
                            .copied()
                            .find(|v| *v != a && *v != b && *v != z)
                            .unwrap();
                        let (answer, word, route) = interview([a, b, z, d], &ts);
                        writeln!(out, "{u} {c} {a} {b} {z} {d} {answer} {word} {route}").unwrap();
                    }
                }
            }
        }
    }
    out.flush().unwrap();
}
