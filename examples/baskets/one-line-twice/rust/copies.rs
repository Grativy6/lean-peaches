//! Count distinct indispensable requirements and explain the surplus.
//! Protocol uses decimal bit masks with the first rival at bit 0.
use std::io::{self, BufRead};

const BASE:u64=1_000_000_000;
#[derive(Clone)]
struct Natural(Vec<u64>);

impl Natural {
    fn small(v:usize)->Self { Self(vec![v as u64]) }
    fn parse(text:&str)->Option<Self> {
        if text.is_empty() || text.len()>512 || !text.bytes().all(|b|b.is_ascii_digit()) ||
           (text.len()>1 && text.starts_with('0')) { return None; }
        let mut n=Self::small(0);
        for d in text.bytes() { n.step(10,(d-b'0') as usize); }
        Some(n)
    }
    fn trim(&mut self) {
        while self.0.len()>1 && self.0.last()==Some(&0) { self.0.pop(); }
    }
    // Factors are at most 17. Carries fit in a machine word.
    fn step(&mut self,factor:usize,digit:usize) {
        let mut c=digit as u64;
        for x in &mut self.0 {
            c+=*x*factor as u64;
            *x=c%BASE;
            c/=BASE;
        }
        if c>0 { self.0.push(c); }
        self.trim();
    }
    fn digit(&mut self,base:usize)->Option<usize> {
        if base==0 { return None; }
        let mut r=0;
        for x in self.0.iter_mut().rev() {
            let z=r*BASE+*x;
            *x=z/base as u64;
            r=z%base as u64;
        }
        self.trim();
        Some(r as usize)
    }
    fn add(&mut self,other:&Self) {
        self.0.resize(self.0.len().max(other.0.len()),0);
        let mut c=0;
        for (i,x) in self.0.iter_mut().enumerate() {
            c+=*x+other.0.get(i).copied().unwrap_or(0);
            *x=c%BASE;
            c/=BASE;
        }
        if c>0 { self.0.push(c); }
    }
    fn minus(&self,other:&Self)->Option<Self> {
        if other.0.len()>self.0.len() { return None; }
        let mut out=self.clone();
        let mut borrow=0;
        for (i,x) in out.0.iter_mut().enumerate() {
            let sub=borrow+other.0.get(i).copied().unwrap_or(0);
            borrow=(*x<sub) as u64;
            *x=*x+borrow*BASE-sub;
        }
        out.trim();
        (borrow==0).then_some(out)
    }
}

impl std::fmt::Display for Natural {
    fn fmt(&self,f:&mut std::fmt::Formatter<'_>)->std::fmt::Result {
        let mut q=self.0.iter().rev();
        write!(f,"{}",q.next().unwrap())?;
        for d in q { write!(f,"{d:09}")?; }
        Ok(())
    }
}

fn num(s:&str)->Option<usize>{
    let v:usize=s.parse().ok()?;
    (s==v.to_string()).then_some(v)
}

fn volume(rows:&[usize],mask:usize)->Natural{
    let mut v=Natural::small(1);
    for &x in rows { v.step((mask&x).count_ones() as usize,0); }
    v
}

fn number(rows:&[usize],tuple:&[usize])->Option<Natural>{
    if tuple.len()!=rows.len() { return None; }
    let mut v=Natural::small(0);
    for (&r,&x) in rows.iter().zip(tuple) {
        if x==0 || x.count_ones()!=1 || x&r!=x { return None; }
        v.step(r.count_ones() as usize,(r&(x-1)).count_ones() as usize);
    }
    Some(v)
}
fn lowest(mask:usize)->usize { mask & mask.wrapping_neg() }
fn at(rows:&[usize],mask:usize,mut index:Natural)->Option<Vec<usize>> {
    let mut result=Vec::with_capacity(rows.len());
    for &r in rows.iter().rev(){
        let mut allowed=r&mask;
        let d=index.digit(allowed.count_ones() as usize)?;
        for _ in 0..d { allowed&=allowed-1; }
        result.push(lowest(allowed));
    }
    result.reverse();
    (index.0==[0]).then_some(result)
}
fn names(u:&[usize])->String {
    if u.is_empty(){return "-".into();}
    u.iter().map(|x|(x.trailing_zeros()+1).to_string()).collect::<Vec<_>>().join(",")
}
fn union(w:&[usize])->usize { w.iter().fold(0,|z,&x|z|x) }
fn meets(d:&[usize],s:usize)->bool { d.iter().all(|g|g&s!=0) }
fn shrink(d:&[usize],s:usize)->Option<usize>{
    if !meets(d,s){return None;}
    let mut small=s;
    let mut rest=s;
    while rest!=0 {
        let x=lowest(rest);
        if meets(d,small^x){small^=x;}
        rest^=x;
    }
    Some(small)
}

// If a row and another share x, one may offer a different name y.
// Keep x in the second. Choosing y in the first cannot give a new minimal line.
fn cause(d:&[usize])->Option<String> {
    if let Some(i)=d.iter().position(|&r|r==0){return Some(format!("empty {}",i+1));}
    for (i,&s) in d.iter().enumerate(){
        if s.count_ones()<2 {continue;}
        for (j,&g) in d.iter().enumerate(){
            if i==j || s&g==0 {continue;}
            let x=lowest(s&g);
            let y=lowest(s^x);
            let mut tuple:Vec<_>=d.iter().map(|&v|lowest(v)).collect();
            tuple[j]=x;
            tuple[i]=y;
            let first=number(d,&tuple)?;
            let a=union(&tuple);
            tuple[i]=x;
            let second=number(d,&tuple)?;
            let b=union(&tuple);
            return Some(format!("fork {} {} {} {} {first} {second} {a} {b}",i+1,j+1,
                x.trailing_zeros()+1,y.trailing_zeros()+1));
        }
    }
    Some("exact".into())
}

// bad[s] becomes true when s is contained in the complement of at least one row.
fn minimal(m:usize,d:&[usize])->Vec<usize>{
    let end=1<<m;
    let mut bad=vec![false;end];
    for &a in d { bad[(end-1)^a]=true; }
    for j in 0..m {
        let b=1<<j;
        for s in 0..end {
            if s&b==0 && bad[s|b] {bad[s]=true;}
        }
    }
    (0..end).filter(|&s|!bad[s] && (0..m).all(|j|s>>j&1==0 || bad[s^(1<<j)])).collect()
}

fn answer(s:&str)->Option<String>{
    if !s.is_ascii() || s.len()>4096{return None;}
    let mut it=s.split_ascii_whitespace();
    let mode=it.next()?;
    let m=num(it.next()?)?;
    if m>17{return None;}
    let full=(1usize<<m)-1;
    let mask=if mode=="copies"{num(it.next()?).filter(|&x|x<=full)?}else{full};
    let pick=if mode=="copies"||mode=="trace"{Some(Natural::parse(it.next()?)?)}else{None};
    let d=it.map(|z|num(z).filter(|&v|v<=full)).collect::<Option<Vec<_>>>()?;
    if d.len()>320{return None;}
    if let Some(index)=pick{
        if mode=="copies" && shrink(&d,mask)!=Some(mask){return None;}
        let tuple=at(&d,mask,index)?;
        let raw=union(&tuple);
        let kept=shrink(&d,raw)?;
        let first=at(&d,kept,Natural::small(0))?;
        return Some(format!("id {} names {} raw {raw} minimal {kept} first {} copies {}",
            number(&d,&tuple)?,names(&tuple),number(&d,&first)?,volume(&d,kept)));
    }
    if mode=="reason" {return cause(&d);}
    if mode!="audit" && mode!="list"{return None;}
    let lines=minimal(m,&d);
    if mode=="list" {
        if lines.len()>256{return Some("limit".into());}
        if lines.is_empty(){return Some("-".into());}
        return Some(lines.iter().map(|&s|format!("{s}:{}",volume(&d,s))).collect::<Vec<_>>().join(" "));
    }
    let mut useful=Natural::small(0);
    for &s in &lines {useful.add(&volume(&d,s));}
    let total=volume(&d,full);
    let different=lines.len();
    let repeats=useful.minus(&Natural::small(different))?;
    let wasted=total.minus(&useful)?;
    Some(format!("{total} {different} {repeats} {wasted} | {}",cause(&d)?))
}

fn main(){
    for line in io::stdin().lock().lines(){
        let Ok(s)=line else{break;};
        println!("{}",answer(&s).as_deref().unwrap_or("invalid"));
    }
}
