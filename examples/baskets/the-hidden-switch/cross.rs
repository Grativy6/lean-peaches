//! Compare the actual paid signatures of all 86 cut/mode inputs.
//! An unknown mode must not be supplied to the receiving side.
#![forbid(unsafe_code)]
use std::io::{self,BufRead};
use std::collections::BTreeSet;
fn need(x:usize)->usize{if (15..=27).contains(&x){x-14}else{0}}
fn fits(xs:&[u8])->bool{
    (0..128u8).all(|k|k.count_ones()<=1||xs.iter().any(|&x|(x^k).count_ones()<=1))
}
fn run(q:&str)->Option<String>{
    let mut it=q.split_ascii_whitespace();
    let labelled=match it.next()?{"labelled"=>true,"blind"=>false,_=>return None};
    let mut yes=[0u64;86];let mut no=[0u64;86];let mut seen=BTreeSet::new();
    let mut calls=0;
    for (j,item) in it.enumerate(){
        if j>=64{return None;}
        let (s,asked)=item.split_once('/')?;
        let rows=s.split(',').map(|a|a.parse::<u8>().ok().filter(|k|*k<128&&k.to_string()==a)).collect::<Option<Vec<_>>>()?;
        if rows.len()!=42||!seen.insert(rows.clone())||asked.len()!=86{return None}
        for (v,x) in asked.bytes().enumerate(){
            match x{b'.'=>continue,b'*'=>(),_=>return None}
            let i=v/2;
            calls+=1;
            if fits(&rows[..i])&&fits(&rows[i..]){yes[v]|=1<<j;}
            else{no[v]|=1<<j;}
        }
    }
    let mut count=0;let mut missing=0;let mut first="-".to_string();
    for i in 0..86{
        for j in (i+1)..86{
            if need(i/2)==need(j/2)||(labelled&&i%2!=j%2){continue;}
            count+=1;
            if (yes[i]&no[j])|(no[i]&yes[j])==0 {
                if missing==0{first=format!("{},{},{},{}",i/2,i%2,j/2,j%2);}
                missing+=1;
            }
        }
    }
    Some(format!("{calls} {count} {missing} {first}"))
}
fn main()->io::Result<()>{
    for q in io::stdin().lock().lines(){println!("{}",run(&q?).unwrap_or_else(||"invalid".to_string()));}
    Ok(())
}
