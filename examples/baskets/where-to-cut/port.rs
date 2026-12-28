//! Synthetic 42-row device. One command per line. The mark and decision
//! leave separately so a reviewer can inspect both. No device access.
#![forbid(unsafe_code)]
use std::io::{self,BufRead};
fn covers(rows:&[u8])->bool {
    // The free empty view already covers weights zero and one.
    (0u8..128).all(|q|q.count_ones()<=1||rows.iter().any(|&x|(x^q).count_ones()<=1))
}
fn encode(cut:u8,rows:&[u8],mode:&str)->u8 {
    let base=if (15..=27).contains(&cut){cut-14}else{0};
    match mode{
        "alias" if cut==16=>0,
        "drift" if rows[0]==0=>base^1,
        _=>base,
    }
}
// This side sees the stamp and list only. In drift mode both functions
// have the same extra dependence on the first row.
fn read(mark:u8,rows:&[u8],mode:&str)->bool {
    let code=if mode=="drift" && rows[0]==0{mark^1}else{mark};
    if code==0||code>13{return false;}
    let (l,r)=rows.split_at(code as usize+14);
    let ans=covers(l)&&covers(r);
    if mode=="decoder"&&code==7{!ans}else{ans}
}
fn n(s:&str)->Option<u8>{
    let x=s.parse::<u8>().ok()?;(x.to_string()==s).then_some(x)
}
fn run(q:&str)->Option<String>{
    let mut fields=q.split_ascii_whitespace();
    let mode=fields.next()?;
    if !matches!(mode,"base"|"alias"|"drift"|"decoder"){return None;}
    let cut=n(fields.next()?)?;
    let rows:Vec<u8>=fields.map(n).collect::<Option<_>>()?;
    if cut>42||rows.len()!=42||rows.iter().any(|x|*x>=128){return None;}
    let mark=encode(cut,&rows,mode);
    Some(format!("{mark} {}",u8::from(read(mark,&rows,mode))))
}
fn main()->io::Result<()>{
    for line in io::stdin().lock().lines(){
        println!("{}",run(&line?).unwrap_or_else(||"invalid".into()));
    }
    Ok(())
}
