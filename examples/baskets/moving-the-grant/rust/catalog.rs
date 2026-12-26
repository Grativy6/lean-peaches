//! Encode a plan, recover a plan and replay an inconsistent switch at four offices.
//! All participating offices are meant to agree on one version before any issuance.
use std::io::{self, BufRead};

fn ways(p: usize, r: usize) -> usize {
    let mut n = 1;
    for j in 1..p { n = n*(r+j)/j; }
    n
}
fn encode(mut cash:usize, row:&[usize])-> Option<usize> {
    let mut value=0;
    for (i,&x) in row.iter().enumerate() {
        let left=row.len()-i-1;
        if x>cash { return None; }
        if left==0 { return (x==cash).then_some(value); }
        for _ in 0..x { value+=ways(left,cash); cash-=1; }
    }
    None
}
fn decode(p:usize, mut cash:usize, mut id:usize)->Option<Vec<usize>> {
    if id>=ways(p,cash) {return None}
    let mut result=Vec::new();
    for left in (1..p).rev() {
        let mut x=0;
        while id>=ways(left,cash) {
            id-=ways(left,cash);
            cash-=1;
            x+=1;
        }
        result.push(x);
    }
    result.push(cash);
    Some(result)
}
fn show(xs:&[usize])->String{
    xs.iter().map(usize::to_string).collect::<Vec<_>>().join(",")
}
fn reply(input:&str)->Option<String>{
    let mut parts=input.split_whitespace();
    let act=parts.next()?;
    let p:usize=parts.next()?.parse().ok()?;
    let r:usize=parts.next()?.parse().ok()?;
    if !(1..=6).contains(&p)||r>12 {return None}
    let rest=parts.map(str::parse::<usize>).collect::<Result<Vec<_>,_>>().ok()?;
    match (act,rest.as_slice()){
        ("plan",[id])=>Some(show(&decode(p,r,*id)?)),
        ("index",row) if row.len()==p=>Some(encode(r,row)?.to_string()),
        ("demand",row) if row.len()==p=>{
            let used=row.iter().try_fold(0usize,|a,&b|a.checked_add(b))?;
            let mut filled=row.to_vec();
            filled[0]+=r.checked_sub(used)?;
            Some(format!("{} {}",encode(r,&filled)?,show(&filled)))
        },
        ("serve",[id,row @ ..]) if row.len()==p=>{
            let allowance=decode(p,r,*id)?;
            Some(show(&allowance.into_iter().zip(row).map(|(g,x)|g.min(*x)).collect::<Vec<_>>()))
        },
        ("switch",[old,new])=>{
            let a=decode(p,r,*old)?;
            let b=decode(p,r,*new)?;
            // Try every snapshot of local version choices, with no request spent yet.
            let mut maximum=0;
            for mask in 0..(1usize<<p) {
                let possible=(0..p).map(|j|if (mask>>j)&1==0 {a[j]} else {b[j]}).sum();
                maximum=maximum.max(possible);
            }
            Some(maximum.to_string())
        }
        _=>None
    }
}
fn main()->io::Result<()>{
    for line in io::stdin().lock().lines() {
        println!("{}",reply(&line?).unwrap_or_else(||"invalid".to_owned()));
    }
    Ok(())
}
