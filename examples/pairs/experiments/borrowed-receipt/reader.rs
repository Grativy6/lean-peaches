//! Start from paths and costs rather than candidate yes/no tables.
//! A cycle is nonempty. The empty path is allowed in every reachability test.
use std::io::{self, Write};
type N = usize;
type W = io::BufWriter<io::Stdout>;
fn emit(out: &mut W, r: [N; 14]) {
    for (j, x) in r.iter().enumerate() {
        if j != 0 {
            write!(out, " ").unwrap()
        }
        write!(out, "{}", x).unwrap()
    }
    writeln!(out).unwrap();
}
fn count(q: N) -> N {
    q.count_ones() as N
}
fn low(x: N) -> N {
    x & x.wrapping_neg()
}
fn index(x: N) -> N {
    x.trailing_zeros() as N
}
fn bit(x: N, k: N) -> bool {
    x & (1 << k) != 0
}
fn reach(edges: N, n: N) -> [N; 8] {
    let mut z = [0; 8];
    let mask = (1 << n) - 1;
    for i in 0..n {
        z[1 << i] = 1 << i | (edges >> (i * n)) & mask
    }
    for k in 0..n {
        for i in 0..n {
            if bit(z[1 << i], k) {
                z[1 << i] |= z[1 << k]
            }
        }
    }
    for s in 1..=mask {
        z[s] = z[low(s)] | z[s ^ low(s)]
    }
    z
}
fn sends(mut a: N, e: N, n: N) -> N {
    let mut out = 0;
    while a != 0 {
        out |= e >> (index(a) * n);
        a ^= low(a);
    }
    out & ((1 << n) - 1)
}
fn returns(e: N, paths: &[N; 8], n: N) -> N {
    let mut looped = 0;
    for u in 0..n {
        for v in 0..n {
            if bit(e, n * u + v) && bit(paths[1 << v], u) {
                looped |= 1 << u
            }
        }
    }
    looped
}
fn closures(paths: &[N; 8], cycles: N, n: N) -> [N; 8] {
    // Encode a family of desk sets by a bit mask, one bit per choice.
    let mut result = [0; 8];
    for start in 0..1 << n {
        for a in 0..1 << n {
            if a & !cycles == 0 {
                result[start] |= 1 << paths[start | a]
            }
        }
    }
    result
}
struct Elements(N);
impl Iterator for Elements {
    type Item = N;
    fn next(&mut self) -> Option<N> {
        if self.0 == 0 {
            return None;
        }
        let i = index(self.0);
        self.0 ^= low(self.0);
        Some(i)
    }
}
fn unweighted(w: &mut W, n: N, e: N) {
    let paths = reach(e, n);
    let ring = returns(e, &paths, n);
    let choices = closures(&paths, ring, n);
    let mut simple = true;
    let mut self_loops = 0;
    for i in 0..n {
        if bit(e, n * i + i) {
            self_loops += 1
        }
        for j in 0..i {
            if bit(paths[1 << i], j) && bit(paths[1 << j], i) {
                simple = false
            }
        }
    }
    let orders: &[[N; 3]] = &[
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ];
    for seed in 0..1 << n {
        let least = paths[seed];
        let high = paths[seed | ring];
        let amounts = count(choices[seed]);
        emit(
            w,
            [
                0,
                n,
                e,
                seed,
                0,
                0,
                least,
                high,
                high ^ least,
                amounts,
                amounts - 1,
                count(seed),
                0,
                0,
            ],
        );
        // A minimum set of paid edges consists of those going backwards
        // (including loops) in some order of the unsupported vertices.
        let mut best = usize::MAX;
        let mut patterns = Vec::new();
        for order in orders {
            let mut strict = 0;
            for i in 0..n {
                for j in 0..n {
                    if !bit(least, i) && !bit(least, j) && bit(e, n * i + j) && order[i] >= order[j]
                    {
                        strict |= 1 << (n * i + j)
                    }
                }
            }
            let amount = count(strict);
            if amount < best {
                best = amount;
                patterns.clear()
            }
            if amount == best && !patterns.contains(&strict) {
                patterns.push(strict)
            }
        }
        emit(
            w,
            [
                3,
                n,
                e,
                seed,
                0,
                0,
                best,
                patterns.len(),
                simple as N,
                if simple { self_loops } else { 0 },
                0,
                0,
                0,
                0,
            ],
        );
    }
}
fn priced(w: &mut W, n: N, a: N, b: N, two: N) {
    let free = reach(a, n);
    let loops = returns(a, &free, n);
    let choices = closures(&free, loops, n);
    let all = reach(a | b | two, n);
    if two == 0 {
        let charged = returns(b, &all, n);
        for x in 0..n {
            let mut at = free[1 << x];
            let mut totals = 0;
            let mut seen = 0;
            for k in 0..=n {
                if at != 0 {
                    totals |= 1 << k
                };
                seen += count(at);
                at = free[sends(at, b, n)];
            }
            let places = all[1 << x];
            let cycle = (places & charged != 0) as N;
            assert_eq!(cycle, totals >> n);
            emit(
                w,
                [
                    1,
                    n,
                    a,
                    b,
                    x,
                    0,
                    places,
                    count(places),
                    cycle,
                    (totals >> count(places)) & 1,
                    totals,
                    seen,
                    0,
                    0,
                ],
            );
        }
    }
    // All-pairs min-plus closure, with a separate check for free cycles.
    let mut distance = [[99usize; 3]; 3];
    for i in 0..n {
        for j in 0..n {
            let k = i * n + j;
            distance[i][j] = if i == j || bit(a, k) {
                0
            } else if bit(b, k) {
                1
            } else if bit(two, k) {
                2
            } else {
                99
            }
        }
    }
    for k in 0..n {
        for i in 0..n {
            for j in 0..n {
                distance[i][j] = distance[i][j].min(distance[i][k] + distance[k][j]);
            }
        }
    }
    for seed in 0..1 << n {
        let mut least = 0;
        let mut high = 0;
        let mut repeated = 0;
        for k in 0..=2 {
            repeated |= all[seed] << (n * k);
            for i in 0..n {
                for j in 0..n {
                    if distance[i][j] <= k {
                        if bit(seed, i) {
                            least |= 1 << (n * k + j)
                        }
                        if bit(seed | loops, i) {
                            high |= 1 << (n * k + j)
                        }
                    }
                }
            }
        }
        // Sum the ways of activating free strongly connected regions in
        // each level. Preserve only tables increasing by inclusion in the
        // second count. Multiplicity is on desk sets, not their generators.
        let mut ways = 0;
        let mut up = 0;
        for x in Elements(choices[seed]) {
            let bonus = sends(x, two, n);
            for y in Elements(choices[seed | sends(x, b, n)]) {
                let possible = choices[seed | bonus | sends(y, b, n)];
                ways += count(possible);
                if x & !y == 0 {
                    for z in Elements(possible) {
                        if y & !z == 0 {
                            up += 1
                        }
                    }
                }
            }
        }
        emit(
            w,
            [
                2,
                n,
                a,
                b,
                two,
                seed,
                least,
                high,
                high ^ least,
                ways,
                up,
                all[seed],
                (least == high) as N,
                (least == high && least == repeated) as N,
            ],
        );
    }
    // Step k identifies targets with a backward path of exactly k edges.
    // Starting from all sources at all three levels builds these sets in parallel.
    let full = (1 << n) - 1;
    let mut active = [full; 3];
    for k in 1..=3 * n {
        let mut next = [0; 3];
        for budget in 0..3 {
            next[budget] = sends(active[budget], a, n);
            if budget >= 1 {
                next[budget] |= sends(active[budget - 1], b, n)
            }
            if budget == 2 {
                next[2] |= sends(active[0], two, n)
            }
            if k == n * (budget + 1) {
                let mut natural = 0;
                for s in Elements(loops) {
                    for v in 0..n {
                        if distance[s][v] <= budget {
                            natural |= 1 << v
                        }
                    }
                }
                assert_eq!(next[budget], natural);
            }
        }
        active = next;
    }
}
fn main() {
    let w = &mut io::BufWriter::new(io::stdout());
    for n in 0usize..=3 {
        for edges in 0..1 << (n * n) {
            unweighted(w, n, edges)
        }
        if n == 0 {
            continue;
        }
        let radix = if n < 3 { 8usize } else { 3 };
        for mut v in 0..radix.pow((n * n) as u32) {
            let mut edges = [0; 3];
            for i in 0..n * n {
                let part = v % radix;
                v /= radix;
                for j in 0..3 {
                    if bit(part, j) {
                        edges[j] |= 1 << i
                    }
                }
            }
            priced(w, n, edges[0], edges[1], edges[2])
        }
    }
    for n in 1..=12 {
        for b in 0..=8 {
            let rank = n * b + n - 1;
            emit(w, [4, n, b, 0, 0, 0, rank, 0, 1, 0, 0, 0, 0, 0])
        }
    }
}
