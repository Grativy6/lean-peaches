//! One quote wording, p disconnected issuing desks, global limit r.
//! "issue p r desk position" uses one-based positions and zero-based physical desk.
//! "merge p r a b ..." gives the count at each desk. "restart" tests local counter loss.
use std::io::{self,BufRead};
use std::collections::BTreeMap;

fn mark(p:usize, r:usize, d:usize, j:usize)->Option<usize>{
    if d>=p || j==0 || j>r {return None}
    let h=r/2;
    Some(if p==1 {j-1}
         else if j<=h {(j-1)*p+d}
         else if 2*j==r+1 {h*p}
         else {(r-j)*p+(d+1)%p})
}

fn evaluate(row:&str)->Option<String>{
    let mut stream=row.split_ascii_whitespace();
    let act=stream.next()?;
    let p:usize=stream.next()?.parse().ok()?;
    let r:usize=stream.next()?.parse().ok()?;
    if p>64 || r>64 {return None}
    let rest=stream.map(str::parse::<usize>).collect::<Result<Vec<_>,_>>().ok()?;
    match (act,rest.as_slice()){
        ("issue",[d,j])=>Some(mark(p,r,*d,*j)?.to_string()),
        ("restart",[d])=>{
            let first=mark(p,r,*d,1)?;
            let next=mark(p,r,*d,1)?;
            Some(format!("lost-counter {first} {next}"))
        }
        ("merge",counts) if counts.len()==p && counts.iter().all(|&a|a<=r)=>{
            let total:usize=counts.iter().sum();
            let mut bins=BTreeMap::new();
            for (d,&copies) in counts.iter().enumerate(){
                for j in 1..=copies{
                    *bins.entry(mark(p,r,d,j)?).or_insert(0usize)+=1;
                }
            }
            let repeated:Vec<_>=bins.iter().filter(|(_,n)|**n>1).map(|(k,_)|k.to_string()).collect();
            let status=if total<=r {"inside"}else{"outside"};
            let collisions=if repeated.is_empty(){"none".to_owned()}else{repeated.join(",")};
            Some(format!("{status} {} {collisions}",bins.len()))
        }
        _=>None
    }
}
fn main()->io::Result<()>{
    for line in io::stdin().lock().lines(){
        println!("{}",evaluate(&line?).unwrap_or_else(||"invalid".into()));
    }
    Ok(())
}
