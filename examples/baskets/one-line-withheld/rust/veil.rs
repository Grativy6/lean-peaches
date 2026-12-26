//! The caller supplies visible columns only. Every appended bit in a
//! completion below is a hypothetical mismatch, never a private amount.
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


fn assess(line: &str) -> Option<String> {
    let mut input=line.split_ascii_whitespace();
    let n=input.next()?;
    let t=n.parse::<usize>().ok()?;
    if t>16 || n!=t.to_string() {return None}
    let mut observed=vec![];
    for x in input{
        if observed.len()==64 {return None}
        let word=if t==0 && x=="-" {""} else {
            if t==0 || x.len()!=t || !x.bytes().all(|b| b==b'0' || b==b'1') {return None}
            x
        };
        observed.push(word);
    }
    let m=observed.len();
    if m==0{return None}
    let mut high=0;
    let mut last=0;
    let mut cases=Vec::new();
    let mut hidden:Vec<u8>=observed.iter().map(|s| u8::from(!s.contains('1'))).collect();
    let may=hidden.contains(&1);
    for j in 0..=m {
        if j>0 {hidden[j-1]=1}
        let mut filled=(t+1).to_string();
        for (bit,word) in hidden.iter().zip(&observed){
            filled.push(' ');
            filled.push(char::from(b'0'+bit));
            filled.push_str(word);
        }
        let report=read(&filled)?;
        let cost=report.strip_prefix("conflict ")?.split_ascii_whitespace().next()?.parse::<usize>().ok()?;
        if j==0 {high=cost}
        else if cost>last || last>cost+1 {return None}
        if cost!=last {
            let mask=hidden.iter().map(|x|char::from(b'0'+x)).collect::<String>();
            cases.push(format!("{cost}:{mask}"));
        }
        last=cost;
    }
    if last!=1 || high!=cases.len(){return None}
    Some(format!("{} {high} {}",if may{"open"}else{"conflict"},cases.join(" ")))
}

fn main()->io::Result<()>{
    for raw in io::stdin().lock().lines(){
        println!("{}",assess(&raw?).unwrap_or_else(||"invalid".into()));
    }
    Ok(())
}
