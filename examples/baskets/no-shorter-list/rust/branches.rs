//! A review certificate for the claim that every view up to a proposed
//! size still has a quote. Each reachable view names a supporting quote.
//! If that quote is challenged, every disagreement is a required branch.
use std::io::{self, BufRead};

fn natural(s:&str)->Option<usize>{
    let v=s.parse().ok()?;
    if s!=usize::to_string(&v){return None}
    Some(v)
}
fn review(line:&str)->Option<String>{
    let mut input=line.split_ascii_whitespace();
    let budget=natural(input.next()?)?;
    let t=natural(input.next()?)?;
    if t>17||budget>t{return None}
    let mut differences=vec![];
    for word in input {
        if differences.len()>=64 {return None}
        let mut mask=0usize;
        if t==0 {
            if word!="-" {return None}
        } else {
            if word.len()!=t {return None}
            for (j,b) in word.bytes().enumerate(){
                match b {b'0'=>(),b'1'=>mask|=1<<j,_=>return None}
            }
        }
        differences.push(mask);
    }
    let mut pending=vec![false;1<<t];
    pending[0]=true;
    let mut proof=String::from("ok");
    for seen in 0..pending.len(){
        if !pending[seen] {continue}
        let row=differences.iter().position(|x|x&seen==0);
        let Some(i)=row else {return Some(format!("refute {seen}"))};
        proof.push_str(&format!(" {seen}:{}",i+1));
        if (seen.count_ones() as usize)<budget{
            for j in 0..t {
                if differences[i]&(1<<j)!=0 {pending[seen|(1<<j)]=true;}
            }
        }
    }
    Some(proof)
}
fn main()->io::Result<()>{
    for raw in io::stdin().lock().lines(){
        println!("{}",review(&raw?).unwrap_or_else(||"invalid".into()));
    }
    Ok(())
}
