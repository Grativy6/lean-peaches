//! A line consists of n, a query mask, and zero or more mask=grant pairs.
//! Print the interval or a certificate of conflict. Never silently replace a row.
use std::io::{self,BufRead};

fn gap(x:u32,y:u32)->u32{(x & !y).count_ones()}
fn inspect(text:&str)->Option<String>{
    let mut fields=text.split_ascii_whitespace();
    let n:u32=fields.next()?.parse().ok()?;
    let query:u32=fields.next()?.parse().ok()?;
    if n>17 || query >= 1<<n {return None}
    let mut rows=Vec::new();
    for cell in fields{
        let (k,v)=cell.split_once('=')?;
        let mask:u32=k.parse().ok()?;
        let grant:u32=v.parse().ok()?;
        if rows.len()==256 || mask >= 1<<n {return None;}
        rows.push((mask,grant));
    }
    for (i,&(k,v)) in rows.iter().enumerate(){
        if v>k.count_ones(){return Some(format!("capacity {i}"));}
    }
    let mut min=0;
    let mut max=query.count_ones();
    for (i,&(x,a)) in rows.iter().enumerate(){
        for (j,&(y,b)) in rows.iter().enumerate(){
            if a > b + gap(x,y){
                return Some(format!("conflict {i} {j} {} {} {b}",x&y,a-gap(x,y)));
            }
        }
        min=min.max(a.saturating_sub(gap(x,query)));
        max=max.min(a+gap(query,x));
    }
    assert!(min<=max);
    Some(format!("{} {min} {max}",if min==max{"forced"}else{"open"}))
}
fn main()->io::Result<()>{
    for line in io::stdin().lock().lines(){
        println!("{}",inspect(&line?).unwrap_or_else(||"invalid".to_owned()));
    }
    Ok(())
}
