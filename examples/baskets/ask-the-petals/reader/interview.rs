//! Rebuild the four readings from each (pool, core) pair and interview by X labels.
//! The branch decisions see a single raw record, never the actual core.
use std::io::{self, Read, Write};
use std::collections::BTreeMap;
fn reject()->! { eprintln!("expected a 96-team census");std::process::exit(2) }
fn interview(x:[u16;4], teams:&[u16])->(u16,String,String) {
    if teams.len()==1 {return (teams[0],"-".into(),"-".into())}
    let common=teams.iter().fold(2047u16,|m,c| m&c);
    let flags:Vec<_>=teams.iter().map(|c|c^common).collect();
    let mut bits=String::new(); let mut route=String::new();
    let mut ask=|seat:usize,f:fn(u16)->bool|{
        let m=flags.iter().enumerate().fold(0u16,|m,(j,t)|
             if x[seat]&t!=0 {m|(1<<j)} else {m});
        let answer=f(m);
        bits.push(if answer {'1'} else {'0'});
        route.push(['A','B','C'][seat]);answer
    };
    let fork=|e:u16|e&1!=0 || e==6;
    let low=|e:u16|e<8;
    let pivot=|e:u16|e&2!=0 && e&24!=0;
    let j=if ask(0,fork){
        if ask(1,fork){
            if ask(2,|e|e&1!=0){0}else if ask(2,pivot){1}else{2}
        }else if ask(0,|e|e&24!=0){
            if ask(0,|e|e&8!=0){3}else{4}
        }else if ask(1,pivot){1}else{2}
    }else{
        let cross=ask(1,|e|e==9 || (e&6!=0 && e&24!=0));
        if ask(if cross{2}else{1},low){
            if ask(0,pivot){1}else{2}
        }else if cross{
            if ask(1,|e|e&8!=0 && e&16==0){3}else{4}
        }else if ask(0,|e|e&8!=0 && e&6!=0){3}else{4}
    };
    (teams[j],bits,route)
}
fn main(){
    let mut raw=String::new();
    if io::stdin().take(4097).read_to_string(&mut raw).is_err() || raw.len()>4096 {reject()}
    let mut pools=BTreeMap::<u16,Vec<u16>>::new();
    for line in raw.lines(){
        let pair:Vec<u16>=line.split_whitespace().map(|s|s.parse::<u16>().unwrap_or_else(|_|reject())).collect();
        if pair.len()!=2 {reject()}
        let (u,c)=(pair[0],pair[1]);
        if u>=2048 || u.count_ones()!=8 || c.count_ones()!=4 || u&c!=c {reject()}
        let list=pools.entry(u).or_default();
        if list.contains(&c){reject()}
        list.push(c);
    }
    if pools.len()!=32 || pools.values().map(Vec::len).sum::<usize>()!=96 {reject()}
    for ts in pools.values_mut(){
        ts.sort_unstable();
        if ts.len()!=1 && !(ts.len()==5 && ts.iter().fold(2047u16,|m,c|m&c).count_ones()==3){reject()}
    }
    let mut out=io::BufWriter::new(io::stdout().lock());
    for (u,ts) in pools{
        for &c in &ts{
            let rs:Vec<_>=(0..11).map(|i|1u16<<i).filter(|b|b&(u^c)!=0).map(|b|b|c).collect();
            for &a in &rs {for &b in &rs {if b==a{continue}
                for &z in &rs {if z==a || z==b{continue}
                    let d=rs.iter().copied().find(|v|*v!=a && *v!=b && *v!=z).unwrap();
                    let (answer,word,route)=interview([a,b,z,d],&ts);
                    writeln!(out,"{u} {c} {a} {b} {z} {d} {answer} {word} {route}").unwrap();
                }
            }}
        }
    }
    out.flush().unwrap();
}
