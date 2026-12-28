//! Enumerate total orders. Find reachable costs by min-plus elimination.
//! Free cycles provide every additional starting point for the greatest table.
//! Line counts come from growing the line by one gate.
use std::collections::{BTreeMap, BTreeSet};
use std::io::{stdout, BufWriter, Write};
type Z = usize;
type Table = [[Z; 4]; 4];
const INF: Z = 20;
fn write_row(out: &mut impl Write, key: [Z; 6], result: [Z; 8]) {
    for k in key {
        write!(out, "{k} ").unwrap();
    }
    for (i, a) in result.iter().enumerate() {
        if i != 0 {
            write!(out, " ").unwrap();
        }
        write!(out, "{a}").unwrap();
    }
    writeln!(out).unwrap();
}
fn wire(n: Z, x: Z, y: Z) -> Z {
    1 << (x * n + y)
}
fn pairs(n: Z, g: Z) -> Vec<(Z, Z)> {
    (0..n)
        .flat_map(|i| (0..n).map(move |j| (i, j)))
        .filter(|&(i, j)| g & wire(n, i, j) != 0)
        .collect()
}
fn walk(n: Z, g: Z, h: Z) -> Table {
    let mut t = [[INF; 4]; 4];
    for i in 0..n {
        t[i][i] = 0;
    }
    for (i, j) in pairs(n, g) {
        if i != j {
            t[i][j] = Z::from(h & wire(n, i, j) != 0);
        }
    }
    for r in 0..n {
        for i in 0..n {
            for j in 0..n {
                t[i][j] = t[i][j].min(t[i][r] + t[r][j]);
            }
        }
    }
    t
}
fn peak(t: Table) -> Z {
    t.iter()
        .flatten()
        .copied()
        .filter(|&z| z < INF)
        .max()
        .unwrap_or(0)
}
fn fixed(out: &mut impl Write, tag: Z, n: Z, g: Z, h: Z) {
    let t = walk(n, g, h);
    let mut cycle = 0;
    for (i, j) in pairs(n, g & !h) {
        if t[j][i] == 0 {
            cycle |= 1 << i;
        }
    }
    for seed in 0..1 << n {
        let mut ans = [0; 8];
        for j in 0..n {
            for i in 0..n {
                if (cycle | seed) & (1 << i) == 0 {
                    continue;
                }
                for b in t[i][j]..4 {
                    ans[4 + b] |= 1 << j;
                    if seed & (1 << i) != 0 {
                        ans[b] |= 1 << j;
                    }
                }
            }
        }
        write_row(out, [tag, n, g, h, seed, 0], ans);
    }
}
fn orders(n: Z) -> Vec<[Z; 4]> {
    fn fill(n: Z, a: &mut [Z; 4], k: Z, got: &mut Vec<[Z; 4]>) {
        if k == n {
            got.push(*a);
            return;
        }
        for j in k..n {
            a.swap(k, j);
            fill(n, a, k + 1, got);
            a.swap(k, j);
        }
    }
    let mut v = Vec::new();
    fill(n, &mut [0, 1, 2, 3], 0, &mut v);
    v
}
fn count(x: Z) -> Z {
    x.count_ones() as Z
}
fn scheme(n: Z, g: Z) -> (Z, Z, Z, Z) {
    let mut todo: Z = (1 << n) - 1;
    let mut stack = Vec::new();
    while todo != 0 {
        let mut path = vec![todo.trailing_zeros() as Z];
        let mut v = path[0];
        while let Some(i) =
            (0..n).find(|x| todo & (1 << x) != 0 && g & wire(n, v, *x) != 0 && !path.contains(x))
        {
            v = i;
            path.push(i);
        }
        path.pop();
        let guide = path.into_iter().find(|&j| g & wire(n, v, j) != 0);
        stack.push((v, guide));
        todo &= !(1 << v);
    }
    let mut high = [false; 4];
    let mut order = [0; 4];
    let (mut bits, mut packed) = (0, 0);
    for (i, (v, other)) in stack.into_iter().rev().enumerate() {
        if let Some(w) = other {
            high[v] = !high[w];
        }
        bits |= Z::from(high[v]) << v;
        order[v] = i;
        packed |= i << (2 * v);
    }
    let (mut reduced, mut h) = (0, 0);
    for (i, j) in pairs(n, g) {
        if high[i] != high[j] || order[i] < order[j] {
            reduced |= wire(n, i, j);
        }
        let x = Z::from(high[i]) * n + order[i];
        let y = Z::from(high[j]) * n + order[j];
        if x >= y {
            h |= wire(n, i, j);
        }
    }
    (bits, packed, reduced, h)
}
fn chart(out: &mut impl Write, n: Z, g: Z, perms: &[[Z; 4]]) {
    let e = pairs(n, g);
    let mut names = BTreeSet::new();
    let mut options = BTreeMap::new();
    for p in perms {
        let (mut name, mut h) = (0, 0);
        for &(i, j) in &e {
            name |= wire(n, p[i], p[j]);
            if p[i] >= p[j] {
                h |= wire(n, i, j);
            }
        }
        names.insert(name);
        options.entry(h).or_insert_with(|| peak(walk(n, g, h)));
    }
    let mut min_price = INF;
    let mut min_depth = INF;
    let mut first = INF;
    let mut at_first = INF;
    for k in 0..=n {
        let mut price = INF;
        let mut wins = Vec::new();
        for (&h, &depth) in &options {
            if depth > k {
                continue;
            }
            if count(h) < price {
                price = count(h);
                wins.clear();
            }
            if count(h) == price {
                wins.push(h);
            }
        }
        let mut result = [0; 8];
        if !wins.is_empty() {
            if price < min_price {
                min_price = price;
                min_depth = k;
            }
            if k < first {
                first = k;
                at_first = price;
            }
            let any = wins.iter().fold(0, |a, b| a | b);
            let all = wins.iter().fold(g, |a, b| a & b);
            result = [
                1,
                price,
                wins.len(),
                wins[0],
                *wins.last().unwrap(),
                any,
                all,
                any & !all,
            ];
        }
        write_row(out, [0, n, g, k, 0, 0], result);
    }
    write_row(
        out,
        [1, n, g, 0, 0, 0],
        [
            first,
            min_price,
            min_depth,
            at_first,
            at_first - min_price,
            *names.first().unwrap(),
            names.len(),
            e.len(),
        ],
    );
    let (colour, rank, keep, h) = scheme(n, g);
    let depth = peak(walk(n, g, h));
    let small = peak(walk(n, keep, h));
    assert!(depth <= small && small <= n / 2);
    assert_eq!(options.get(&h), Some(&depth));
    write_row(
        out,
        [2, n, g, 0, 0, 0],
        [colour, rank, keep, h, depth, small, depth - first, count(h)],
    );
    fixed(out, 3, n, g, h);
}
fn lines(out: &mut impl Write) {
    let mut grid = BTreeMap::from([((0, 0), 1)]);
    for n in 1..=17 {
        for k in 0..n {
            let mut r = [0; 8];
            let mut best = 100;
            for (&(x, y), &v) in &grid {
                r[0] += v;
                if x > k || y > k {
                    continue;
                }
                r[1] += 1;
                r[2] += v;
                if x.max(y) == k {
                    r[3] += v;
                }
                if x + y < best {
                    best = x + y;
                    r[4] = best;
                    r[5] = 0;
                }
                if x + y == best {
                    r[5] += v;
                }
                if x == y {
                    r[6] += v;
                }
                if x + y >= n {
                    r[7] += v;
                }
            }
            write_row(out, [5, n, 0, k, 0, 0], r);
        }
        let mut more = BTreeMap::new();
        for ((x, y), v) in grid {
            for step in [(x + 1, y), (x, y + 1), (x + 1, y + 1)] {
                *more.entry(step).or_insert(0) += v;
            }
        }
        grid = more;
    }
}
fn main() {
    let mut out = BufWriter::new(stdout().lock());
    for n in 0..=4 {
        let perms = orders(n);
        for g in 0..1 << (n * n) {
            if n == 4 && (0..4).any(|i| g & wire(n, i, i) != 0) {
                continue;
            }
            chart(&mut out, n, g, &perms);
        }
    }
    for h in 0..=4700 {
        if h & !4700 == 0 {
            fixed(&mut out, 4, 4, 4700, h);
        }
    }
    lines(&mut out);
    out.flush().unwrap();
}
