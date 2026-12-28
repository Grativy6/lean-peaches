//! Review a checklist while several lines are removed together.
//! Bit x in a rule means rival x. Bit i in a batch means checklist line i.
//! Use a 64-bit native target for up to 63 listed lines.
use std::io::{self, BufRead};

fn number(s:&str)->Option<usize>{
    let k=s.parse::<usize>().ok()?;
    (k.to_string()==s).then_some(k)
}
fn members(m:usize,s:usize)->impl Iterator<Item=usize>{
    (0..m).filter(move |j|s & (1<<j)!=0)
}
fn waiting(m:usize,seq:&str)->Option<usize>{
    let mut seen=0usize;
    let mut late=0;
    for z in seq.split(','){
        let i=number(z)?.checked_sub(1)?;
        if i>m || seen&(1<<i)!=0{return None;}
        if seen&1!=0 { late|=1<<(i-1); }
        seen|=1<<i;
    }
    (seen==(1<<(m+1))-1).then_some(late)
}
fn route(m:usize,u:usize)->String{
    let mut order=Vec::with_capacity(m+1);
    order.extend(members(m,!u).map(|i|i+2));
    order.push(1);
    order.extend(members(m,u).map(|i|i+2));
    order.iter().map(|i|i.to_string()).collect::<Vec<_>>().join(",")
}

fn failures(d:&[usize],u:usize)->usize{
    d.iter().enumerate().fold(0,|a,(i,&v)|if v&u==v {a|(1<<i)} else {a})
}
fn list(d:&[usize],cut:usize)->Vec<usize>{
    // Closing a pair under simultaneous failure may introduce more lines.
    // This search has at most k(k-1)/2 candidates even for 63 lines.
    let mut xs=Vec::new();
    for i in members(d.len(),cut){
        for j in members(i,cut) {
            let f=failures(d,d[i]|d[j]);
            if f&!cut==0 {xs.push(f);}
        }
    }
    xs.sort_unstable_by_key(|x|(x.count_ones(),*x));
    xs.dedup();
    let mut out=Vec::new();
    for a in xs {
        if !out.iter().any(|&v| v&a==v){out.push(a);}
    }
    out
}
fn bill(m:usize,d:&[usize],t:usize)->String{
    let end=1usize<<m;
    let mut failed=vec![0usize;end];
    for (i,&v) in d.iter().enumerate(){failed[v]|=1<<i;}
    // Gather every line whose names all lie in each waiting set.
    for j in 0..m{
        let bit=1<<j;
        for u in 0..end {
            if u&bit!=0{failed[u]|=failed[u^bit];}
        }
    }
    let mut fact=vec![1u64;m+2];
    for j in 1..=m+1{fact[j]=fact[j-1]*(j as u64);}
    let (mut base,mut single,mut extra)=(0u64,0u64,0u64);
    for (u,f) in failed.into_iter().enumerate(){
        if f&!t!=0{continue;}
        let n=u.count_ones() as usize;
        let ways=fact[n]*fact[m-n];
        match f.count_ones(){0=>base+=ways,1=>single+=ways,_=>extra+=ways}
    }
    let mut msg=format!("was {base} singles {single} extra {extra} now {}",base+single+extra);
    if let Some(&b)=list(d,t).first(){
        assert!(extra>0);
        let u=members(d.len(),b).fold(0,|a,i|a|d[i]);
        assert_eq!(failures(d,u),b);
        let kind=if b==t{"first"}else{"contains"};
        msg.push_str(&format!(" {kind} {b} waiting {u} order {}",route(m,u)));
    }else{
        assert_eq!(extra,0);msg.push_str(" additive");
    }
    msg
}
fn answer(line:&str)->Option<String>{
    if !line.is_ascii() || line.len()>4096{return None;}
    let mut p=line.split_ascii_whitespace();
    let cmd=p.next()?;
    let m=number(p.next()?)?;
    if m>17{return None;}
    let t=number(p.next()?)?;
    let late=if cmd=="order"{Some(waiting(m,p.next()?)?)}else{None};
    let d=p.map(|q|number(q).filter(|&s|s<(1<<m))).collect::<Option<Vec<_>>>()?;
    if d.len()>63 || d.len()>=usize::BITS as usize || t>>d.len()!=0{return None;}
    match cmd{
        "impact"=>Some(bill(m,&d,t)),
        "find"=>{
            let tags=list(&d,t).into_iter().map(|v|v.to_string()).collect::<Vec<_>>();
            Some(if tags.is_empty(){"-".to_string()}else{tags.join(" ")})
        },
        "order"=>{
            let u=late?;
            let f=failures(&d,u);
            let verdict=if f==0{"same"}else if f&!t!=0{"blocked"}else if f.count_ones()==1{"single"}else{"extra"};
            Some(format!("waiting {u} failed {f} {verdict}"))
        },
        _=>None
    }
}
fn main(){
    for row in io::stdin().lock().lines(){
        let Ok(s)=row else{break;};
        println!("{}",answer(&s).as_deref().unwrap_or("invalid"));
    }
}
