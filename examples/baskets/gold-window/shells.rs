mod lattice;
use std::io::{self,Read,Write};
fn pop(mut n:usize)->usize{
    let mut p=2;let mut count=6;
    while p<=n{
        if p*p>n{p=n}
        let mut e=0;
        while n%p==0{e+=1;n/=p}
        if p%3==1{count*=1+e}
        if p%3==2&&e%2==1{return 0}
        p+=1;
    }
    count
}
fn main(){
    let mut buf=String::new();io::stdin().take(32).read_to_string(&mut buf).unwrap();
    let (l,h)=match buf.as_str(){"S100\n"=>(1,100),"S377\n"=>(101,377),"S10000\n"=>(378,10000),"S20736\n"=>(10001,20736),_=>std::process::exit(2)};
    let mut out=vec![];
    for n in l..=h{
        let t=lattice::sector(n);let s=pop(n);assert_eq!(s,6*t.len());
        out.extend((s as u16).to_le_bytes());
        for(x,y)in t{out.extend([x as u8,y as u8])}
    }
    io::stdout().write_all(&out).unwrap()
}
