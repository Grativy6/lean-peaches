//! One-edit reader. The input is two space-separated lists or a dash for an empty side.
//! No catalog of offices. First recover A by paired counts, then read B from its summits.
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, BufRead};
type Bag = BTreeMap<i64, i64>;
type Answer<T> = Result<T, &'static str>;
const LIMIT: i64 = 23;
fn hit(row:&Bag,x:i64)->i64 {*row.get(&x).unwrap_or(&0)}
fn add(row:&mut Bag,x:i64,d:i64) {
    let k=hit(row,x)+d;
    if k==0 {row.remove(&x);} else {row.insert(x,k);}
}
fn parse(s:&str)->Answer<Bag> {
    let mut b=Bag::new();
    if s!="-" {
        for w in s.split(',') {
            if w.len()>7||w.starts_with('0')||w.is_empty()||!w.bytes().all(|c|c.is_ascii_digit()){return Err("syntax")}
            let x:i64=w.parse().map_err(|_|"syntax")?;
            if x>1_000_000{return Err("outside")}
            add(&mut b,x,1);
        }
    }
    Ok(b)
}
fn size(b:&Bag)->i64{b.values().sum()}
fn variants(a:&Bag)->Vec<Bag>{
    let odd:Vec<_>=a.iter().filter_map(|(&x,&n)|if n%2==1 {Some(x)}else{None}).collect();
    match odd.as_slice() {
        []=>vec![a.clone()],
        [x]=>[-1,1].map(|sign|{let mut t=a.clone();add(&mut t,*x,sign);t}).to_vec(),
        [x,y]=>[-1,1].map(|sign|{let mut t=a.clone();add(&mut t,*x,sign);add(&mut t,*y,-sign);t}).to_vec(),
        _=>vec![]
    }
}
fn read_first(a:&Bag)->Option<(i64,Vec<i64>)>{
    if a.is_empty(){return Some((1,vec![]))}
    let m=*a.first_key_value()?.0+*a.last_key_value()?.0;
    let mut row=a.clone();
    let mut product=1;
    let mut ns=vec![];
    while let Some((&x,_))=row.first_key_value() {
        let f=m/x;
        if m%x!=0 || !(2..=(LIMIT+1)/2+1).contains(&f){return None}
        for j in 1..f {
            if hit(&row,x*j)<2{return None}
            add(&mut row,x*j,-2);
        }
        product*=f;
        ns.push(2*(f-1));
    }
    (product==m).then_some((m,ns))
}
fn debit(b:&mut Bag,m:i64,f:i64,n:i64) {
    for j in 1..=f{add(b,m*j*(f+1-j),-n)}
}
fn change(before:&Bag,after:&Bag)->Bag {
    let mut d=before.clone();
    for (&x,&n) in after{add(&mut d,x,-n)}
    d
}
fn fix(delta:&Bag,side:char)->Option<String>{
    let (mut extra,mut missing)=(0,0);
    for (&x,&n) in delta {
        match n {
            1 if extra==0=>extra=x,
            -1 if missing==0=>missing=x,
            _=>return None,
        }
    }
    if missing==0 && extra==0{Some("clean".to_string())}else{Some(format!("{side} {extra} {missing}"))}
}
fn choices(n:i64)->Vec<i64> {
    // n is within one of twice the multiplicity. Signed residues may be negative.
    (0..=(LIMIT+1)/2).filter(|&k|(2*k-n).abs()<=1).collect()
}
fn inspect(a:&Bag,b:&Bag,v:&Bag,out:&mut BTreeSet<String>){
    let Some((m,mut lengths))=read_first(v) else{return};
    let mut rest=b.clone();
    let n=size(b)+1;
    let mut spent=0;
    for f in (5..=n).rev() {
        let c=(f+1)/2;
        let p=(f+1)%2;
        let high=m*c*(c+p);
        let points=hit(&rest,high)+hit(&rest,high-m*(p+1));
        let copies=(points+1).max(0)/(3+p);
        if (points-copies*(3+p)).abs()>1{return}
        spent+=copies*f;
        if spent>n{return}
        if copies>0 {
            debit(&mut rest,m,f,copies);
            for _ in 0..copies {lengths.push(2*f-1)}
        }
    }
    let amended=change(a,v);
    let evens=lengths.iter().filter(|&&x|x%2==0).count();
    for two in choices(hit(&rest,2*m)){
        for three in choices(hit(&rest,3*m)){
            for four in choices(hit(&rest,6*m)){
                let odds=two+three+four+(lengths.len()-evens)as i64;
                if odds<3||odds%2==0{continue}
                if (hit(&rest,4*m)-(three+2*four)).abs()>1{continue}
                let mut left=rest.clone();
                let mut manual=lengths.clone();
                for (f,r) in [(2,two),(3,three),(4,four)]{
                    debit(&mut left,m,f,r);
                    for _ in 0..r {manual.push(2*f-1)}
                }
                if !amended.is_empty()&&!left.is_empty(){continue}
                let act=if amended.is_empty(){fix(&left,'B')}else{fix(&amended,'A')};
                if let Some(action)=act {
                    manual.sort_unstable();
                    let shape=manual.iter().map(i64::to_string).collect::<Vec<_>>().join(",");
                    out.insert(format!("candidate {shape} {action}"));
                }
            }
        }
    }
}
fn answer(s:&str)->Answer<String>{
    let (x,y)=s.split_once(' ').ok_or("syntax")?;
    let (a,b)=(parse(x)?,parse(y)?);
    if size(&a)+size(&b)>LIMIT{return Err("outside")}
    let mut out=BTreeSet::new();
    for v in variants(&a){inspect(&a,&b,&v,&mut out)}
    match out.len(){
        0=>Ok("none".to_string()),
        1=>Ok(out.pop_first().unwrap()),
        _=>Err("rivals"),
    }
}
fn main()->io::Result<()>{
    for line in io::stdin().lock().lines() {
        match answer(&line?) {Ok(r)=>println!("{r}"),Err(msg)=>println!("{msg}")}
    }
    Ok(())
}
