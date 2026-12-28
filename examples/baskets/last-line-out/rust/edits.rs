//! How many orders does a missing condition change?
//! Whole lines and all one-name deletions share the same waiting-set calculation.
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

struct Audit {
    m:usize,
    fact:Vec<u64>,
    // Pass on waiting set U means some row has no rival left.
    pass:Vec<bool>,
    // Losing exactly one rule can only help if exactly that rule failed.
    only:Vec<Option<usize>>,
    loosen:Vec<u64>,
    // fee[V] is the number of original passes with every member of V still waiting.
    fee:Vec<u64>,
}
impl Audit {
    fn new(m:usize,rows:&[usize])->Self{
        let end=1usize<<m;
        let mut pass=vec![false;end];
        for &a in rows {pass[(end-1)^a]=true;}
        for j in 0..m {
            let bit=1<<j;
            for s in 0..end {
                if s&bit==0 && pass[s|bit] {pass[s]=true;}
            }
        }
        let mut fact=vec![1u64;m+2];
        for k in 1..=m+1 {fact[k]=k as u64*fact[k-1];}
        let mut only=vec![None;end];
        let mut loosen=vec![0;end];
        let mut fee=vec![0;end];
        for u in 0..end{
            let k=u.count_ones() as usize;
            let price=fact[k]*fact[m-k];
            if pass[u]{fee[u]=price;continue;}
            let mut core=0;
            for j in members(m,u) {
                if pass[u^(1<<j)] {core|=1<<j;}
            }
            // Every violated minimal rule contains the core. The core is
            // itself a violated rule precisely in the unique-failure case.
            if !pass[core] {only[u]=Some(core);loosen[core]+=price;}
        }
        for j in 0..m{
            let bit=1<<j;
            for u in 0..end{
                if u&bit==0 {fee[u]+=fee[u|bit];}
            }
        }
        Self{m,fact,pass,only,loosen,fee}
    }
    fn rule(&self,s:usize)->bool {self.only[s]==Some(s)}
    fn price(&self,s:usize,drop:usize)->u64{
        if drop==0 {self.loosen[s]} else {self.fee[s^drop]}
    }
    fn changes(&self,u:usize,s:usize,drop:usize)->bool{
        if drop==0 {self.only[u]==Some(s)}
        else {self.pass[u] && (s^drop)&u==(s^drop)}
    }
    fn all(&self)->String{
        let mut list=vec![];
        for s in 0..self.pass.len(){
            if !self.rule(s){continue;}
            let mut line=format!("{s}:{}",self.price(s,0));
            for j in members(self.m,s) {line.push_str(&format!(",{}={}",j+1,self.price(s,1<<j)));}
            list.push(line);
        }
        format!("all {} pass {} rules {} |{}",self.fact[self.m+1],self.fee[0],list.len(),list.join(" "))
    }
    fn detail(&self,s:usize,drop:usize)->String{
        let base=s^drop;
        let k=base.count_ones() as usize;
        let floor=self.fact[k]*self.fact[self.m-k];
        let price=self.price(s,drop);
        let more=members(self.m,!base).find(|j|self.changes(base|(1<<j),s,drop));
        let ext=more.map(|i|i+1).unwrap_or(0);
        let change=if drop==0{"admit"}else{"refuse"};
        let example=route(self.m,base);
        format!("{change} {price} floor {floor} base {base} order {example} extra {ext}")
    }
}

fn answer(line:&str)->Option<String>{
    if !line.is_ascii() || line.len()>4096 {return None;}
    let mut p=line.split_ascii_whitespace();
    let cmd=p.next()?;
    let m=number(p.next()?)?;
    if m>17 {return None;}
    let (s,drop)=match cmd {
        "all"=>(0,0),
        "price"|"order"=>{
            let s=number(p.next()?)?;
            let j=number(p.next()?)?;
            if s>=1<<m || j>m {return None;}
            let drop=if j==0 {0} else {1<<(j-1)};
            if s&drop!=drop {return None;}
            (s,drop)
        }
        _=>return None,
    };
    let late=if cmd=="order"{Some(waiting(m,p.next()?)?)}else{None};
    let rows=p.map(|z|number(z).filter(|&x|x<1<<m)).collect::<Option<Vec<_>>>()?;
    if rows.len()>320{return None;}
    let a=Audit::new(m,&rows);
    if cmd=="all"{return Some(a.all());}
    if !a.rule(s){return Some("not-minimal".into());}
    if let Some(u)=late{
        let yes=a.pass[u];
        let after=yes^a.changes(u,s,drop);
        return Some(format!("waiting {u} before {} after {}",u8::from(yes),u8::from(after)));
    }
    Some(a.detail(s,drop))
}
fn main(){
    for record in io::stdin().lock().lines(){
        let Ok(s)=record else{break;};
        println!("{}",answer(&s).as_deref().unwrap_or("invalid"));
    }
}
