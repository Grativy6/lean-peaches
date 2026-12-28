//! Use twice the real component and the coefficient of sqrt(3) in the doubled imaginary component.
use std::io::{self,Read,Write};
fn factors(p:usize)->(i32,i32){
    match p {7=>(5,1),13=>(7,1),19=>(8,2),31=>(11,1),_=>unreachable!()}
}
fn endpoint(order:&[usize],sign:usize)->(u16,u16){
    let(mut a,mut b)=(2,0);
    for (i,&p)in order.iter().enumerate(){
        let(c,mut d)=factors(p);
        if sign>>i&1==1{d=-d}
        let(s,t)=(a*c-3*b*d,a*d+b*c);
        assert!(s%2==0&&t%2==0);a=s/2;b=t/2;
    }
    for _ in 0..6{
        if b>=0 && a>b{return (((a-b)/2)as u16,b as u16)}
        (a,b)=((a+3*b)/2,(b-a)/2)
    }
    unreachable!()
}
fn paths(n:usize,chosen:&mut Vec<usize>,out:&mut Vec<u8>){
    if n==1{
        for s in 0..(1<<chosen.len()){
            let (x,y)=endpoint(chosen,s);out.extend(x.to_le_bytes());out.extend(y.to_le_bytes())
        }
        return
    }
    for p in [7,13,19,31]{
        if n%p==0{chosen.push(p);paths(n/p,chosen,out);chosen.pop();}
    }
}
fn main(){
    let mut q=String::new();io::stdin().take(32).read_to_string(&mut q).unwrap();
    let n=[49,91,343,637,1729,2401,8281,2821].into_iter().find(|n|q==format!("P{n}\n")).unwrap_or_else(||std::process::exit(2));
    let mut out=vec![];paths(n,&mut vec![],&mut out);
    io::stdout().write_all(&out).unwrap()
}
