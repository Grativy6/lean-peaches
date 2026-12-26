//! Supply the forward and inverse row orders. Never receive the hidden rows.
//! A column of an invoice corresponds to a row of this Boolean comparison.
use std::io::{self,BufRead};

fn show(seq:&[usize])->String {
    seq.iter().map(|x|(x+1).to_string()).collect::<Vec<_>>().join(",")
}
fn group(line:&str)->Option<String>{
    let mut args=line.split_ascii_whitespace();
    let n=args.next()?;
    let t=n.parse::<usize>().ok()?;
    if n!=t.to_string()||t>17{return None}
    let (mut a,mut z)=(vec![],vec![]);
    for (i,row) in args.enumerate() {
        if i>=64{return None}
        if t==0 {
            if row!="-" {return None}
        } else if row.len()!=t || !row.bytes().all(|x|x==b'0'||x==b'1'){return None}
        if row.contains('1'){a.push(i)}else{z.push(i)}
    }
    let count=a.len();
    if count+z.len()==0 {return None}
    a.extend_from_slice(&z);
    let mut inv=vec![0;a.len()];
    for (slot,&original) in a.iter().enumerate(){inv[original]=slot}
    Some(format!("{count} {} {} {}",z.len(),show(&a),show(&inv)))
}
fn main()->io::Result<()>{
    for raw in io::stdin().lock().lines(){
        println!("{}",group(&raw?).unwrap_or_else(||"invalid".into()));
    }
    Ok(())
}
