//! Independent solver for GG42. Each supplied payload gets a string of 43
//! positions. A '*' means asked, '.' means skipped. A slot is never a zero by default.
#![forbid(unsafe_code)]
use std::io::{self,BufRead};
use std::collections::{BTreeMap,BTreeSet};
fn add(mut seen:u128,row:u8)->u128{
    seen|=1u128<<row;
    for j in 0..7{seen|=1u128<<(row^(1<<j));}
    seen
}
fn prefix(it:impl Iterator<Item=u8>)->Vec<bool>{
    let mut x=add(0,0);
    let mut v=vec![false];
    for b in it{x=add(x,b); v.push(x==u128::MAX);}
    v
}
fn take(line:&str)->Option<String>{
    let mut copies=BTreeSet::new();
    let mut yes=[0u64;43];let mut no=[0u64;43];
    let mut live=0;let mut outside=0;
    let mut it=line.split_ascii_whitespace();
    if it.next()? != "GG42"{return None;}
    for (t,chunk) in it.enumerate(){
        if t>=64{return None;}
        let (slots,flags)=chunk.split_once('/')?;
        if flags.len()!=43{return None;}
        let rows=slots.split(',').map(|s|s.parse::<u8>().ok()
            .filter(|x|*x<128&&x.to_string()==s)).collect::<Option<Vec<_>>>()?;
        if rows.len()!=42||!copies.insert(rows.clone()){return None;}
        let a=prefix(rows.iter().copied());
        let b=prefix(rows.iter().rev().copied());
        for (i,op) in flags.bytes().enumerate(){
            match op {b'.'=>continue,b'*'=>(),_=>return None}
            if (15..=27).contains(&i){live+=1;}else{outside+=1;}
            if a[i]&&b[42-i]{yes[i]|=1<<t;}else{no[i]|=1<<t;}
        }
    }
    let mut hist=BTreeMap::new();let mut first=None;
    for i in 15..=27{
        for j in 0..=42{
            if (15..=i).contains(&j){continue;}
            let witnesses=(yes[i]&no[j])|(no[i]&yes[j]);
            *hist.entry(witnesses.count_ones()).or_insert(0u32)+=1;
            if witnesses==0 && first.is_none(){first=Some((i,j));}
        }
    }
    let gap=match first{None=>"-".to_string(),Some((i,j))=>format!("{i},{j}")};
    let spectrum=hist.iter().map(|(k,x)|format!("{k}:{x}")).collect::<Vec<_>>().join(",");
    Some(format!("{live} {outside} {spectrum} {gap}"))
}
fn main()->io::Result<()>{
    for q in io::stdin().lock().lines(){println!("{}",take(&q?).unwrap_or_else(||"invalid".into()));}
    Ok(())
}
