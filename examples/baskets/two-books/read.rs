//! Direct scan for shared messages. Paths and plans arrive over stdin.
//! File order fixes module IDs. Natural label zero is the text PriceLaw.
#![forbid(unsafe_code)]
use std::{collections::{BTreeMap,BTreeSet},fs,io::{self,BufRead}};
type Word = (String,usize);
fn main(){
    let mut input = io::stdin().lock().lines().map(Result::unwrap);
    let mut vocabulary = BTreeMap::<String,Vec<usize>>::new();
    let mut keys=vec![BTreeSet::new()];
    for id in 1..=101{
        let f=fs::read_to_string(input.next().unwrap()).unwrap();
        let mut set=BTreeSet::new();
        for l in f.lines(){
            let Some(label)=l.strip_prefix("@@ ") else{continue};
            if !label.ends_with("Law"){continue}
            assert!(label.bytes().all(|x|x==b'_'||x.is_ascii_alphanumeric()));
            assert!(set.insert(label.to_owned()));
            vocabulary.entry(label.to_owned()).or_default().push(id);
        }
        assert!(!set.is_empty());keys.push(set);
    }
    let mut shared:Vec<_>=vocabulary.iter().filter(|(_,v)|v.len()>1).collect();
    shared.sort_by_key(|(k,_)|(k.as_str()!="PriceLaw",k.as_str()));
    for (k,(name,ids)) in shared.iter().enumerate(){
        println!("H {k} {name} {}",ids.iter().map(usize::to_string).collect::<Vec<_>>().join(","));
    }
    for j in 1..=101{
        for i in 1..j{
            if !keys[j].is_disjoint(&keys[i]){println!("E {i} {j}")}
        }
    }
    let mut books=BTreeMap::<usize,BTreeMap<Word,usize>>::new();
    for owner in [8,24,26,28,33,34,45]{
        let plan:Vec<usize>=input.next().unwrap().split_whitespace().map(|x|x.parse().unwrap()).collect();
        assert_eq!(plan.len(),102);
        assert_eq!(&plan[..8],[0,1,1,1,0,0,2,0]);
        let mut stamps=BTreeMap::new();
        let mut capacity=0;
        for i in 1..=101{
            for key in &keys[i]{
                assert!(stamps.insert((key.clone(),plan[i]),i).is_none(),"duplicate mark");
            }
            capacity=capacity.max(plan[i]+1);
            if i>=7{
                let cost=vocabulary.values().map(|v|v.partition_point(|&key|key<=i)).max().unwrap();
                let extra=if owner==8{34}else{8};
                assert_eq!(capacity,cost+usize::from(i==extra));
                println!("P {owner} {i} {capacity}");
            }
        }
        assert_eq!(stamps[&("PriceLaw".to_owned(),2)],owner);
        for ((key,stamp),i) in &stamps{println!("D {owner} {key} {stamp} {i}");}
        books.insert(owner,stamps);
    }
    assert!(input.next().is_none());
    for west in [24,26,28,33,34,45]{
        let a=&books[&west]; let b=&books[&8];
        for (s,m) in a.keys().chain(b.keys()).collect::<BTreeSet<_>>(){
            let key=(s.clone(),*m);
            let x=*a.get(&key).unwrap_or(&0);let y=*b.get(&key).unwrap_or(&0);
            let strict=if x==y{x}else{0};
            let valid=if x==0||y==0{x+y}else{strict};
            println!("G {west} {s} {m} {x} {y} {strict} {valid}");
        }
    }
}
