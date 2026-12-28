//! A block is readable if and only if each pair of its requested bits
//! assumes at most two joint values in the selected half of the files.
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, Write};
type N = usize;
fn patterns(n: N) -> Vec<Vec<N>> {
    let mut pool = vec![vec![]];
    for _ in 0..n {
        let mut next = Vec::new();
        for row in pool {
            let size = row.iter().max().map_or(0, |v| v + 1);
            for k in 0..=size {
                let mut extended = row.clone();
                extended.push(k);
                next.push(extended);
            }
        }
        pool = next;
    }
    pool
}
fn pack(p: &[N]) -> N {
    p.iter().rev().fold(0, |n, s| (n << 3) | s)
}
fn ties(p: &[N]) -> N {
    let mut t = 0;
    for i in 0..p.len() {
        for j in i + 1..p.len() {
            if p[i] == p[j] {
                t |= 1 << (4 * i + j);
            }
        }
    }
    t
}
fn violations(s: N, n: N) -> N {
    let mut bad = 0;
    for i in 0..n {
        for j in i + 1..n {
            let mut classes = 0usize;
            for x in 0..1 << n {
                if s >> x & 1 != 0 {
                    classes |= 1 << ((x >> i & 1) * 2 + (x >> j & 1));
                }
            }
            if classes.count_ones() > 2 {
                bad |= 1 << (4 * i + j);
            }
        }
    }
    bad
}
fn count(p: &[N]) -> N {
    p.iter().copied().collect::<BTreeSet<_>>().len()
}
fn measure(out: &mut impl Write, n: N) -> io::Result<()> {
    let parts = patterns(n);
    let flags: Vec<_> = parts.iter().map(|p| ties(p)).collect();
    let labels: Vec<_> = parts.iter().map(|p| pack(p)).collect();
    let costs: Vec<_> = parts.iter().map(|p| count(p)).collect();
    let words = 1 << n;
    let limit = (1usize << words) - 1;
    let bad: Vec<_> = (0..=limit).map(|s| violations(s, n)).collect();
    let mut freq = BTreeMap::new();
    let mut nonconstant = BTreeMap::new();
    for s in 0..=limit {
        let a: Vec<_> = (0..parts.len())
            .filter(|&t| flags[t] & bad[limit ^ s] == 0)
            .collect();
        let b: Vec<_> = (0..parts.len())
            .filter(|&t| flags[t] & bad[s] == 0)
            .collect();
        let lo = a.iter().map(|&j| costs[j]).min().unwrap();
        let hi = b.iter().map(|&j| costs[j]).min().unwrap();
        let mut pivot = 0;
        for k in 0..n {
            if (0..words).all(|x| (s >> x ^ s >> (x ^ (1 << k))) & 1 == 1) {
                pivot |= 1 << k;
            }
        }
        let ones = s.count_ones() as N;
        let zeros = words - ones;
        writeln!(
            out,
            "1 {n} {s} 0 0 0 {ones} {} {} {lo} {hi} {pivot}",
            a.len(),
            b.len()
        )?;
        for &i in &a {
            for &j in &b {
                let k = (flags[i], flags[j]);
                *freq.entry(k).or_insert(0usize) += 1;
                let live = ones != 0 && zeros != 0;
                if live {
                    *nonconstant.entry(k).or_insert(0usize) += 1
                }
                writeln!(
                    out,
                    "2 {n} {} {} {s} 0 {zeros} {ones} {} {} {} {}",
                    labels[i],
                    labels[j],
                    zeros.max(ones),
                    N::from(ones > 0) * costs[j],
                    N::from(zeros > 0) * costs[i],
                    N::from(live)
                )?;
            }
        }
    }
    for i in 0..parts.len() {
        for j in 0..parts.len() {
            let k = (flags[i], flags[j]);
            let mut common = 0;
            for x in 0..n {
                let mut incident = 0;
                for z in 0..n {
                    incident |= 1 << (4 * x + z);
                    incident |= 1 << (4 * z + x)
                }
                if (flags[i] | flags[j]) & !incident == 0 {
                    common |= 1 << x;
                }
            }
            let inject = N::from(flags[i] == 0) + 2 * N::from(flags[j] == 0);
            writeln!(
                out,
                "0 {n} {} {} 0 0 {} {inject} {common} {} {} {}",
                labels[i],
                labels[j],
                freq.get(&k).unwrap_or(&0),
                costs[i],
                costs[j],
                nonconstant.get(&k).unwrap_or(&0)
            )?;
        }
    }
    for p in patterns(2 * n) {
        let (a, b) = p.split_at(n);
        let ok = *freq.get(&(ties(a), ties(b))).unwrap_or(&0);
        let m = count(&p);
        let mut bare = n;
        let mut heard = n;
        for z in 0..m {
            let mut hits = 0;
            let mut cnt = [0, 0];
            for j in 0..n {
                if a[j] == z {
                    cnt[0] += 1
                }
                if b[j] == z {
                    cnt[1] += 1
                }
                if a[j] == z || b[j] == z {
                    hits += 1;
                }
            }
            bare = bare.min(hits);
            for k in cnt {
                if k > 0 {
                    heard = heard.min(k)
                }
            }
        }
        writeln!(
            out,
            "3 {n} {} 0 0 0 {ok} {m} {bare} {heard} {} {}",
            pack(&p),
            N::from(ok != 0 && bare == n),
            N::from(ok != 0 && heard == n)
        )?;
    }
    Ok(())
}
fn demo(out: &mut impl Write, n: N) -> io::Result<()> {
    let limit = 1 << n;
    let m = (n - 1).max(1);
    for x in 0..limit {
        for y in 0..limit {
            let i = (0..n).find(|j| y >> j & 1 == 1).unwrap_or(0);
            let first = x & 1;
            let mut labels: Vec<_> = (0..m).collect();
            labels.rotate_left(first % m);
            let j = if i == 0 { 0 } else { i - 1 };
            let q = labels[j];
            let k = if n == 1 {
                0
            } else {
                1 + labels.iter().position(|&c| c == q).unwrap()
            };
            let reply = x >> k & 1;
            let value = if i == 0 { first } else { reply };
            for z in 0..limit {
                let verdict = N::from(x >> i & 1 == z >> i & 1);
                assert_eq!(value == z >> i & 1, verdict == 1);
                writeln!(
                    out,
                    "4 {n} {x} {y} {z} 0 {i} {first} {q} {reply} {value} {verdict}"
                )?;
            }
        }
    }
    Ok(())
}

const OLD: [N; 14] = [
    0, 21, 60, 86, 100, 142, 146, 153, 173, 183, 197, 200, 240, 254,
];

fn child(root: N, c: N) -> N {
    let j = c / 2 - 1;
    if j >= root {
        j + 1
    } else {
        j
    }
}
fn answer(name: N, x: N) -> N {
    let root = name / 256;
    let branch = x >> root & 1;
    let c = if branch == 0 {
        name / 16 % 16
    } else {
        name % 16
    };
    if c < 2 {
        c
    } else {
        (x >> child(root, c) & 1) ^ (c & 1)
    }
}

fn scan(xs: &[N], f: impl Fn(N) -> N) -> N {
    xs.iter().enumerate().map(|(i, &x)| f(x) << i).sum()
}

fn bench(out: &mut impl Write) -> io::Result<()> {
    let mut lookup = BTreeMap::new();
    for v in 0..2048 {
        let sig = scan(&OLD, |x| answer(v, x));
        let head = *lookup.entry(sig).or_insert(v);
        assert!((0..256).all(|x| answer(head, x) == answer(v, x)));
    }
    let mut support = BTreeMap::new();
    for (&s, &v) in &lookup {
        let initial = answer(v, 0);
        let mut checked = BTreeSet::new();
        for note in 0usize..16 {
            let (i, a) = (note / 2, note % 2);
            let held = |x: N| answer(v, (x & !(1 << i)) | (a << i));
            let old = scan(&OLD, held);
            let named = lookup[&old];
            assert!((0..256).all(|x| held(x) == answer(named, x)));
            if s == old {
                continue;
            }
            // The first branch pairs indices by XOR 1. The second pairs
            // indices by XOR 5, with a polarity reversal at 5 and 7.
            let (group, flip) = if initial == 0 {
                (i / 2, 0)
            } else {
                (i.min(i ^ 5), N::from(i == 5 || i == 7))
            };
            let base = if initial == 0 {
                [171, 173, 181, 213][group]
            } else {
                [213, 82, 84, 74][group]
            };
            let y = base ^ (255 * (flip ^ a));
            let got = answer(v, y);
            let bit = got ^ (i & 1);
            assert!(checked.insert((old, bit)));
            let row = support.entry(y).or_insert([0usize; 3]);
            row[0] += 1;
            row[1 + initial] |= 1 << note;
            writeln!(
                out,
                "6 {v} {named} {note} 0 0 {initial} {y} {got} {bit} {s} {old}"
            )?;
        }
    }
    for (y, [number, a, b]) in support {
        writeln!(
            out,
            "7 {y} 0 0 0 0 {number} {a} {b} {} {} {}",
            (a | b).count_ones(),
            a.count_ones(),
            b.count_ones()
        )?;
    }
    Ok(())
}
fn main() -> io::Result<()> {
    let mut out = io::BufWriter::new(io::stdout().lock());
    for n in 1..=4 {
        measure(&mut out, n)?;
        demo(&mut out, n)?;
    }
    for wanted in 0usize..16 {
        for kept in 0usize..16 {
            let misses = 8 * (wanted & !kept).count_ones();
            writeln!(
                out,
                "5 {wanted} {kept} 0 0 0 {} {} {} {} {misses} {}",
                wanted.count_ones(),
                kept.count_ones(),
                1 << wanted.count_ones(),
                1 << kept.count_ones(),
                N::from(misses == 0)
            )?;
        }
    }
    bench(&mut out)?;
    out.flush()
}
