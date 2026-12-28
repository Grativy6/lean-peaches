//! Use occupied ranks. In the central branch group actual possible
//! breakpoints. For the opener census certify the lower bound with disjoint edges.
use std::collections::BTreeMap;
use std::io::{self, Write};
type N = usize;
fn alive(i: N, b: N) -> u128 {
    let h = [1, 16, 32][i];
    let k = 65 - h;
    let mut mask = 0;
    for j in 0..66 {
        if h == j || k == j {
            continue;
        }
        let ix = j - N::from(j > h) - N::from(j > k);
        if !(b..b + 17).contains(&ix) {
            mask |= 1 << j
        }
    }
    mask
}
fn bit(m: u128, j: N) -> N {
    ((m >> j) & 1) as N
}
fn protected(s: u128) -> N {
    2 * bit(s, 16) + bit(s, 49)
}

const UNIT: [N; 20] = [
    1, 32, 33, 64, 18, 20, 22, 24, 26, 28, 30, 35, 37, 39, 41, 43, 45, 47, 23, 42,
];
const MODES: [(N, N); 12] = [
    (1, 0),
    (2, 24),
    (2, 41),
    (2, 39),
    (3, 22),
    (3, 23),
    (3, 24),
    (3, 41),
    (3, 42),
    (3, 43),
    (4, 24),
    (4, 41),
];
const ORDER: [N; 14] = [35, 18, 37, 20, 39, 22, 41, 24, 43, 26, 45, 28, 47, 30];
const ENDS: u128 = (1 << 1) | (1 << 64);
fn mirror(j: N, flip: bool) -> N {
    if flip {
        65 - j
    } else {
        j
    }
}
struct Bench {
    cube: u128,
    rev: bool,
    step: N,
    n: N,
    code: u64,
    reply: N,
    asked: u128,
}
impl Bench {
    fn read(&mut self, qs: &[N]) {
        self.step += 1;
        assert!(!qs.is_empty());
        for &t in qs {
            let j = mirror(t, self.rev);
            let idx = UNIT.iter().position(|&u| u == j).unwrap();
            self.n += 1;
            self.code += self.step as u64 * 5u64.pow(idx as u32);
            self.reply |= bit(self.cube, j) << idx;
            assert_eq!((self.asked >> t) & 1, 0);
            self.asked |= 1 << t;
        }
    }
    fn v(&self, j: N) -> N {
        assert_eq!(bit(self.asked, j), 1);
        bit(self.cube, mirror(j, self.rev))
    }
    fn send(&mut self, r: N, q: N, group: N, hard: &[(u128, N)]) -> N {
        match q {
            0 => self.read(&UNIT[..18]),
            39 => self.read(&[39, 26]),
            _ => self.read(&[q]),
        }
        if group == 0 {
            return 1;
        }
        if group != 3 {
            let side = if group == 1 {
                [33, 64, 18, 32, 1]
            } else {
                [32, 1, 47, 33, 64]
            };
            if r >= 2 {
                self.read(&side[..if r == 2 { 5 } else { 3 }])
            }
            let [u, v, c, x, y] = side;
            if self.v(u) != self.v(v) {
                return 2 * self.v(v);
            }
            let last = if self.v(c) != 0 { x } else { y };
            if r > 2 {
                self.read(&[last])
            }
            return 2 * (self.v(c) ^ self.v(last));
        }
        if r == 1 {
            if self.v(1) == self.v(64) {
                return 2 * self.v(1);
            }
            return 2 * (ORDER.iter().filter(|&&j| self.v(j) != (j % 2)).count() % 2);
        }
        let mut possible = 0u32;
        for &(s, h) in hard {
            let differs = if q == 39 {
                bit(s, 39) != self.v(39) || bit(s, 26) != self.v(26)
            } else {
                bit(s, q) != self.v(q)
            };
            if !differs {
                possible |= 1 << h
            }
        }
        if possible == 0 {
            self.read(&[1]);
            return 2 * self.v(1);
        }
        for j in 1..r {
            let width = match (r, j) {
                (3, 1) => 3,
                (4, 1) => 4,
                (4, 2) => 2,
                _ => 1,
            };
            let start = possible.trailing_zeros() as N;
            let stop = 31 - possible.leading_zeros() as N;
            let mut list = if j == 1 { vec![1, 64] } else { Vec::new() };
            for u in (start + width..=stop).step_by(width) {
                list.push(ORDER[u - 1])
            }
            if list.is_empty() {
                break;
            }
            self.read(&list);
            if j == 1 && self.v(1) == self.v(64) {
                return 2 * self.v(1);
            }
            for u in (start + width..=stop).step_by(width) {
                let left = (1u32 << u) - 1;
                possible &= if self.v(ORDER[u - 1]) == u % 2 {
                    left
                } else {
                    !left
                };
            }
            if possible.count_ones() == 1 {
                break;
            }
        }
        assert_eq!(possible.count_ones(), 1);
        2 * (possible.trailing_zeros() as N % 2)
    }
}
fn programs(out: &mut impl Write, rows: &[u128]) -> io::Result<()> {
    let hard = rows
        .iter()
        .filter(|&&s| protected(s) == 3)
        .map(|&s| {
            let x = ORDER.iter().filter(|&&j| bit(s, j) != j % 2).count();
            (s, x)
        })
        .collect::<Vec<_>>();
    for (case, &(r, q)) in MODES.iter().enumerate() {
        let rev = q >= 41;
        for (k, &s) in rows.iter().enumerate() {
            let g = protected(s);
            for w in 0..=66 {
                if w == 16 || w == 49 {
                    continue;
                }
                let mut b = Bench {
                    cube: s ^ (1 << w),
                    rev,
                    step: 0,
                    n: 0,
                    code: 0,
                    reply: 0,
                    asked: 0,
                };
                let choice = b.send(
                    r,
                    mirror(q, rev),
                    if rev { (g % 2) * 2 + g / 2 } else { g },
                    &hard,
                );
                assert_eq!(choice, k / 48);
                writeln!(
                    out,
                    "0 {case} {} {} {w} 0 {g} {choice} {} {} {} {}",
                    k / 48,
                    k % 48,
                    b.step,
                    b.n,
                    b.code,
                    b.reply
                )?;
            }
        }
    }
    Ok(())
}
// The two paths and the offset rungs, indexed as in the card.
// The left and right path coordinates use the same parity convention.
type Graph = [u32; 30];
fn endpoints(k: N) -> (N, N) {
    match k {
        0..=13 => (k, k + 1),
        14..=27 => (k + 1, k + 2),
        _ => (k - 28, k - 28 + 16),
    }
}
fn append(g: &mut Graph, u: N, seen: &mut u32, links: &mut [N; 30], active: u32) -> bool {
    let mut next = g[u] & active;
    while next != 0 {
        let j = next.trailing_zeros() as N;
        next &= next - 1;
        if *seen & (1 << j) != 0 {
            continue;
        }
        *seen |= 1 << j;
        if links[j] == 30 || append(g, links[j], seen, links, active) {
            links[j] = u;
            return true;
        }
    }
    false
}
fn matching(g: &mut Graph, active: u32) -> N {
    let mut links = [30; 30];
    let mut n = 0;
    for u in 0..30 {
        if u % 15 % 2 == 0 && active & (1 << u) != 0 && append(g, u, &mut 0, &mut links, active) {
            n += 1
        }
    }
    n
}
fn solution(edges: u64) -> (N, u32) {
    let mut g = [0; 30];
    for k in 0..42 {
        if edges >> k & 1 != 0 {
            let (i, j) = endpoints(k);
            g[i] |= 1 << j;
            g[j] |= 1 << i
        }
    }
    let mut remaining = (1u32 << 30) - 1;
    let n = matching(&mut g, remaining);
    // Fix the minimum unsigned mask by first trying to omit each high bit.
    let mut chosen = 0u32;
    for j in (0..30).rev() {
        if remaining >> j & 1 == 0 {
            continue;
        }
        remaining ^= 1 << j;
        let need = g[j] & remaining;
        if (chosen | need).count_ones() as N + matching(&mut g, remaining ^ need) <= n {
            chosen |= need;
            remaining ^= need
        } else {
            chosen |= 1 << j
        }
    }
    assert_eq!(chosen.count_ones() as N, n);
    for t in 0..30 {
        if chosen >> t & 1 == 0 {
            assert_eq!(g[t] & !chosen, 0)
        }
    }
    (n, chosen)
}
fn census(out: &mut impl Write, rows: &[u128]) -> io::Result<()> {
    let mut cache = BTreeMap::new();
    let addr = |idx: N| if idx < 15 { 17 + idx } else { 34 + idx - 15 };
    let mut index = BTreeMap::new();
    for k in 0..42 {
        let (i, j) = endpoints(k);
        let gap = 1u128 << addr(i) | 1u128 << addr(j);
        index.insert(gap, k);
    }
    let live = (0..66).filter(|&i| i != 16 && i != 49).collect::<Vec<N>>();
    let mut setups = vec![(0, 66, 66)];
    for &x in &live {
        setups.push((1, x, 66));
        for &y in &live {
            if y > x {
                setups.push((2, x, y))
            }
        }
    }
    for (n, x, y) in setups {
        let first = [x, y]
            .into_iter()
            .filter(|j| *j != 66 && *j != 1 && *j != 64)
            .collect::<Vec<_>>();
        let e = n - first.len();
        let mut high = 0;
        for reply in 0..1usize << first.len() {
            let ok = |s: u128| {
                protected(s) == 3
                    && first
                        .iter()
                        .enumerate()
                        .all(|(i, &j)| bit(s, j) == reply >> i & 1)
            };
            let mut edges = 0u64;
            let aa = rows[..48]
                .iter()
                .copied()
                .filter(|s| ok(*s))
                .collect::<Vec<_>>();
            let cc = rows[96..]
                .iter()
                .copied()
                .filter(|s| ok(*s))
                .collect::<Vec<_>>();
            for &a in &aa {
                for &c in &cc {
                    let gap = (a ^ c) & !ENDS;
                    if let Some(&k) = index.get(&gap) {
                        edges |= 1 << k
                    }
                }
            }
            let (r, p) = *cache.entry(edges).or_insert_with(|| solution(edges));
            let physical = (0..30)
                .filter(|&j| p >> j & 1 != 0)
                .fold(0u128, |b, j| b | 1 << addr(j));
            for &v in &aa {
                for &w in &cc {
                    assert_ne!((v ^ w) & physical, 0)
                }
            }
            high = high.max(r);
            writeln!(
                out,
                "1 {n} {x} {y} {reply} 0 {} {} {edges} {} {r} {p}",
                aa.len(),
                cc.len(),
                edges.count_ones()
            )?
        }
        let price = n + 2 - e + high;
        writeln!(
            out,
            "2 {n} {x} {y} 0 0 {e} {high} {price} {} {} {}",
            price - n,
            N::from(price == 8),
            N::from(price == 10)
        )?
    }
    Ok(())
}
fn main() -> io::Result<()> {
    let mut out = io::BufWriter::new(io::stdout().lock());
    let rows: Vec<u128> = (0..144).map(|u| alive(u / 48, u % 48)).collect();
    programs(&mut out, &rows)?;
    census(&mut out, &rows)?;
    out.flush()
}
