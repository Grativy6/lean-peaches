//! Receive 101 filenames followed by two space-separated mark vectors.
//! Rebuild both dictionaries by direct insertion, compare the two ways of reading them.
#![forbid(unsafe_code)]
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, BufRead};
use std::fs;
type Map = BTreeMap<(String,usize),usize>;
fn main() {
    let mut lines = io::stdin().lock().lines().map(Result::unwrap);
    let mut keys=vec![BTreeSet::new()];
    let mut owners:BTreeMap<String,Vec<usize>>=BTreeMap::new();
    for id in 1..=101 {
        let source=fs::read_to_string(lines.next().unwrap()).unwrap();
        let mut set=BTreeSet::new();
        for line in source.lines() {
            let mut parts=line.split_ascii_whitespace();
            if parts.next()!=Some("@@") {continue}
            let title=parts.next().unwrap();
            assert!(parts.next().is_none());
            assert!(title.bytes().all(|b|b.is_ascii_alphanumeric() || b==b'_'));
            if !title.ends_with("Law") {continue}
            assert!(set.insert(title.to_owned()));
            owners.entry(title.to_owned()).or_default().push(id);
        }
        assert!(!set.is_empty());
        keys.push(set);
    }
    let mut tables=Vec::new();
    for step in [8,34] {
        let plan:Vec<usize>=lines.next().unwrap().split_ascii_whitespace()
            .map(|s|s.parse().unwrap()).collect();
        assert_eq!(plan.len(),102);
        assert_eq!(&plan[1..=7],[1,1,1,0,0,2,0]);
        let mut table=Map::new();
        let mut most=0;
        for id in 1..=101 {
            most=most.max(plan[id]);
            for name in &keys[id] {
                assert!(table.insert((name.clone(),plan[id]),id).is_none());
            }
            if id>=7 {
                let peak=owners.values().map(|x|x.iter().filter(|&&j|j<=id).count()).max().unwrap();
                assert_eq!(most+1,peak+usize::from(id==step));
                println!("P {step} {id} {peak} {}",most+1);
            }
        }
        tables.push(table);
    }
    assert!(lines.next().is_none());
    for (label,ids) in &owners {
        for i in ids {println!("H {label} {i}");}
    }
    for j in 1..=101 {
        for i in 1..j {
            if !keys[i].is_disjoint(&keys[j]) { println!("E {i} {j}"); }
        }
    }
    let union:BTreeSet<_>=tables.iter().flat_map(|table|table.keys()).collect();
    for key in union {
        println!("X {} {} {} {}",key.0,key.1,tables[0].get(key).unwrap_or(&0),
            tables[1].get(key).unwrap_or(&0));
    }
}
