//! All disagreement masks are supplied in invoice order, leftmost is line 1.
//! This bounded reader tries every subset up to 17 lines. Ties use the
//! smallest numerical mask, with line 1 the low bit.
use std::io::{self,BufRead};
fn read(line:&str)->Option<String>{
    let mut words=line.split_ascii_whitespace();
    let size=words.next()?;
    let t=size.parse::<usize>().ok()?;
    if t>17 || t.to_string()!=size {return None}
    let mut mismatch=Vec::new();
    for word in words {
        if mismatch.len()>=64 {return None}
        let mut row=0u32;
        if t==0 {
            if word!="-" {return None}
        } else {
            if word.len()!=t {return None}
            for (i,b) in word.bytes().enumerate(){
                match b {b'0'=>(),b'1'=>row|=1<<i,_=>return None}
            }
        }
        mismatch.push(row);
    }
    let exact:Vec<_>=mismatch.iter().enumerate().filter(|(_,v)|**v==0)
        .map(|(j,_)|(j+1).to_string()).collect();
    if !exact.is_empty(){return Some(format!("match {}",exact.join(" ")))}
    let mut cost=18;
    let mut mask=0;
    let mut ties=0;
    for v in 0u32..(1<<t) {
        let k=v.count_ones();
        if k>cost || mismatch.iter().any(|r|r&v==0){continue}
        if k<cost {cost=k;mask=v;ties=0}
        ties+=1;
    }
    let mut out=format!("conflict {cost} {mask} {ties}");
    for i in 0..t {
        let bit=1<<i;
        if mask&bit!=0{
            // Name a quote that becomes viable after deleting just this line.
            let j=mismatch.iter().position(|r|r&mask==bit)?;
            out.push_str(&format!(" {}",j+1));
        }
    }
    Some(out)
}

fn main()->io::Result<()>{
    for raw in io::stdin().lock().lines(){
        println!("{}",read(&raw?).unwrap_or_else(||"invalid".into()));
    }
    Ok(())
}
