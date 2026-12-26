//! Exact implications of two models. The first command reads only the
//! public profile. The second tests hypothetical columns of comparison flags.
use std::io::{self,BufRead};
fn parse_num(s:&str)->Option<u64>{
    let n=s.parse::<u64>().ok()?;
    if n.to_string()==s {Some(n)}else{None}
}
fn compare(line:&str)->Option<String>{
    let mut args=line.split_ascii_whitespace();
    match args.next()? {
        "profile"=>{
            let u=parse_num(args.next()?)?;
            let z=parse_num(args.next()?)?;
            let h=parse_num(args.next()?)?;
            if h==0 || u.checked_add(z)?>64 || u+z==0 || args.next().is_some(){return None}
            let top=u+h.min(z);
            let live=if z>0 {"open"}else{"conflict"};
            let choices=if z>0||u==1 {vec![1]}else{vec![1,u]};
            let free=(1..=top).map(|x|x.to_string()).collect::<Vec<_>>().join(",");
            let shared=choices.iter().map(u64::to_string).collect::<Vec<_>>().join(",");
            let verdict=if free==shared {"same"}else{"different"};
            Some(format!("{live} {free} {shared} {verdict}"))
        },
        "block"=>{
            let n=parse_num(args.next()?)? as usize;
            if !(1..=64).contains(&n){return None}
            let (mut universal,mut first)=(None,None);
            for (i,word) in args.enumerate(){
                if i>=4096 || word.len()!=n || !word.bytes().all(|b| b==b'0'||b==b'1'){return None}
                if !word.contains('0') {universal.get_or_insert(i+1);}
                else if word.contains('1'){first.get_or_insert((i+1,word));}
            }
            // A single universal mismatch dominates any mixed terms later or earlier.
            if let Some(x)=universal{return Some(format!("one {x}"))}
            if let Some((i,w))=first{
                let price:String=w.bytes().map(|x|if x==b'0'{'1'}else{'0'}).collect();
                return Some(format!("challenge {i} {price}"))
            }
            Some("unchanged".into())
        },
        _=>None,
    }
}
fn main()->io::Result<()>{
    for raw in io::stdin().lock().lines(){
        println!("{}",compare(&raw?).unwrap_or_else(||"invalid".into()));
    }
    Ok(())
}
