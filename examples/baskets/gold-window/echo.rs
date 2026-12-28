//! Append two exact root digits per step. Little-endian limbs keep the full remainder.
mod dial;
use std::io::{self,Read,Write};
#[derive(Clone)]
struct Big(Vec<u32>);
impl Big{
    fn shift(&mut self,k:u32,x:u32){
        let mut c=x as u64;
        for v in &mut self.0{let t=((*v as u64)<<k)+c;*v=t as u32;c=t>>32}
        if c!=0{self.0.push(c as u32)}
    }
    fn take(&mut self,q:&Self)->bool{
        if self.0.len()<q.0.len()||(self.0.len()==q.0.len()&&self.0.iter().rev().lt(q.0.iter().rev())){return false}
        let mut borrow=0i64;
        for(i,v)in self.0.iter_mut().enumerate(){
            let d=*v as i64-q.0.get(i).copied().unwrap_or(0)as i64-borrow;
            borrow=if d<0{1}else{0};*v=d as u32;
        }
        assert_eq!(borrow,0);
        while self.0.len()>1&&self.0.last()==Some(&0){self.0.pop();}
        true
    }
    fn residue(&self,m:u32)->u32{
        self.0.iter().rev().fold(0u64,|r,&x|((r<<32)+x as u64)%m as u64)as u32
    }
}
struct Rad{r:Big,s:Big}
impl Rad{
    fn new(m:u64)->Self{
        let a=180*m*m;let b=a.isqrt();
        Self{r:Big(vec![b as u32]),s:Big(vec![(a-b*b)as u32])}
    }
    fn advance(&mut self){
        for _ in 0..2{
            self.s.shift(2,0);let mut step=self.r.clone();step.shift(2,1);
            let answer=self.s.take(&step);self.r.shift(1,answer as u32)
        }
    }
    fn near(&self,q:u32)->u32{((self.r.residue(2*q)+1)/2)%q}
}
fn main(){
    let mut q=String::new();io::stdin().take(32).read_to_string(&mut q).unwrap();
    let m=[1,10,100,1000,10000].into_iter().find(|s|q==format!("E{s}\n")).unwrap_or_else(||std::process::exit(2));
    let mut unit=Rad::new(1);let mut scaled=Rad::new(m as u64);let mut out=vec![];
    for k in 0..=512{
        let spoke=((if k==0{9}else{6})-unit.near(6))%6;
        // The exact difference is in [-5000,5000], so a signed 16-bit residue determines it.
        let gap=(unit.near(65536)*m+65536-scaled.near(65536))as u16 as i16;
        assert!(gap.abs()<=5000);
        out.push(spoke as u8);out.extend(gap.to_le_bytes());unit.advance();scaled.advance()
    }
    let(mut a,mut b)=(1usize,1usize);
    for _ in 1..=31{
        let (j,r)=dial::dial(a*a,m as usize);out.push(j);out.extend(r.to_le_bytes());(a,b)=(b,a+b)
    }
    io::stdout().write_all(&out).unwrap()
}
