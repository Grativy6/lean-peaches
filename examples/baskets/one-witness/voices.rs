//! Rebuild a chronological word from successive wall decisions, then project it.
//! 0 = vertical crossing (x), 1 = horizontal crossing (y). Model data, no device I/O.
use std::io::{self,Read,Write};
type Curve=[i128;6];
const H:Curve=[290,-1623,-245,-198825,274110,-131857839];
const EARLY:Curve=[-284039262010000,-1070470000000000,-25440000000000000,
    5562384214312451800,-16143578182700000000,-5778266635398730000881];
const LATE:Curve=[-217965913270000,-2625740000000000,-36910000000000000,
    7903944368324118600,-23137869563400000000,-8435200618331819340687];
const MIXED:Curve=[-284039112010000,-1070470000000000,-25440000000000000,
    5562383960902451800,-16143578182700000000,-5778266528371033500881];
const G:i128=2000000;
const LO:[i128;2]=[1688076732,-173241302];
const HI:[i128;2]=[1690286444,-172337454];
fn visible(x:i128,mask:u8)->bool{
    if mask==255{return true}
    let mut d=1;
    for k in (0..7).rev(){
        if (x/d)%2!=0 && x%d==0{return mask&(1<<k)!=0}
        d*=10;
    }
    mask&128!=0
}
fn trace([a,b,c,d,e,f]:Curve,m:[u8;2])->Option<Vec<u8>>{
    let mut p=LO;
    let mut out=Vec::with_capacity(3113560);
    while p!=HI{
        let x=p[0]+1;
        let y=p[1]+1;
        let i=if x>HI[0]{1}else if y>HI[1]{0}else{
            let t=x*(a*x+b*y+d*G)+y*(c*y+e*G)+f*G*G;
            if t==0{return None}
            usize::from(t>0)
        };
        p[i]+=1;
        if visible(p[i],m[i]){out.push(i as u8);}
    }
    Some(out)
}
fn plans()->Option<Vec<u8>>{
    let w=trace(H,[255,255])?;
    let v=trace(EARLY,[255,255])?;
    let tags:Vec<_>=w.iter().zip(&v).enumerate().filter(|(_,(&a,&b))|a!=b).map(|(i,_)|i).collect();
    if tags.len()!=14{return None}
    let key=|word:&[u8]|{
        let mut p=LO;
        let mut z=Vec::new();
        for (j,&d) in word.iter().enumerate(){
            p[d as usize]+=1;
            if z.len()<tags.len() && tags[z.len()]==j{z.push(p[d as usize])}
        }
        z
    };
    let mut left=key(&w);
    let mut right=key(&v);
    // Bit order is chronological pair, then x before y, irrespective of the first event.
    let order:Vec<_>=left.chunks_exact(2).flat_map(|c|[c[0].max(c[1]),c[0].min(c[1])]).collect();
    for z in left.iter_mut().chain(right.iter_mut()){*z=order.iter().position(|x|x==z)? as i128;}
    let mut buf=Vec::with_capacity(16384);
    for mask in 0..16384u32{
        let f=|&&i:&&i128|mask & (1u32 << (i as u32))!=0;
        buf.push(u8::from(left.iter().filter(f).eq(right.iter().filter(f))));
    }
    Some(buf)
}
fn answer(s:&str)->Option<Vec<u8>>{
    if s.trim()=="plans" {return plans()}
    let mut fields=s.split_ascii_whitespace();
    let c=match fields.next()?{"arc"=>H,"early"=>EARLY,"late"=>LATE,"mixed"=>MIXED,_=>return None};
    let x=fields.next()?.parse::<u8>().ok()?;
    let y=fields.next()?.parse::<u8>().ok()?;
    if fields.next().is_some(){return None}
    trace(c,[x,y])
}
fn main(){
    let mut s=String::new();
    if io::stdin().take(65).read_to_string(&mut s).is_err() || s.len()>64{std::process::exit(2)}
    match answer(&s){Some(out)=>io::stdout().write_all(&out).unwrap(),None=>std::process::exit(2)}
}
