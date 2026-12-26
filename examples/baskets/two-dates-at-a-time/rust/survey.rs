//! Enumerate all subsets of the possible complete histories. No assumption
//! of matched directions, connected timestamps or nonempty sender support.
use std::collections::BTreeMap;

fn main() {
    let n = 3;
    let t = 3;
    let world = n * (1usize << t);
    let views = [0b011usize, 0b101, 0b110, 0b111];
    let mut rivals = [[0u32; 4]; 24];
    for (p, &view) in views.iter().enumerate() {
        let mut groups = BTreeMap::new();
        for r in 0..world {
            let i = r >> t;
            let mut trace = Vec::new();
            for k in 0..t {
                if view & (1<<k) == 0 {continue}
                let j = (i + if r & (1<<k) != 0 {1} else {n-1}) % n;
                trace.push((1usize << i) | (1usize << j));
            }
            groups.entry(trace).or_insert_with(Vec::new).push(r);
        }
        for group in groups.values() {
            for &a in group {
                for &b in group {
                    if (a>>t) != (b>>t) {rivals[a][p] |= 1<<b}
                }
            }
        }
    }
    let mut passing = [0u32;8];
    let mut bad = [0u32;8];
    let mut full = 0;
    for scope in 0u32..(1<<world) {
        let mut live = scope;
        let mut ok = 15u8;
        while live != 0 && ok != 0 {
            let r = live.trailing_zeros() as usize;
            live &= live-1;
            for (k, &alt) in rivals[r].iter().enumerate() {
                if alt & scope == 0 {ok &= !(1<<k)}
            }
        }
        full += u32::from(ok & 8 != 0);
        let mut tests = ok & 7;
        loop {
            passing[tests as usize] += 1;
            bad[tests as usize] += u32::from(ok & 8 == 0);
            if tests == 0 {break}
            tests = (tests-1) & ok;
        }
    }
    println!("{} lawful choices of admission set, including empty. {full} protect every admitted run globally.",1usize<<world);
    println!("Schedule bits from right: 1+2, 1+3, 2+3. Passing scopes / failed on full trace.");
    for j in 0usize..8 {
        println!("{j:03b}  {} / {}",passing[j],bad[j]);
    }
}
