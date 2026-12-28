//! Smallest strip through any k square centers (scaled by the normal's L1 norm).
//! Only the x,y columns are consumed. Pair normals and the two axes cover
//! every change of projection order within an orthant.
use std::io::{self,Read};
type P=(i64,i64);
fn parse(raw:&str)->Result<Vec<P>,&'static str>{
    let mut out=Vec::new();
    let f=|v:&str|v.parse::<i64>().ok().filter(|x|(-10000..=10000).contains(x)).ok_or("coordinate");
    for line in raw.lines(){
        if out.len()>=62{return Err("too many")}
        let (x,y)=line.split_once(',').ok_or("need two coordinates")?;
        let p=(f(x)?,f(y)?);
        if out.contains(&p){return Err("duplicate")}
        out.push(p);
    }
    if out.len()<3{return Err("at least 3 points")}
    Ok(out)
}


fn gcd(mut a:i64,mut b:i64)->i64{
    while b!=0{let r=a%b;a=b;b=r}
    a.abs()
}
fn best(pts:&[P],k:usize)->(i64,i64,u64){
    let mut dirs=vec![(1,0),(0,1)];
    for(i,&(x,y)) in pts.iter().enumerate(){for &(a,b) in &pts[..i]{dirs.push((y-b,a-x));}}
    let(mut num,mut den,mut mask)=(0i64,0i64,0u64);
    for (u,v) in dirs{
        let mut values:Vec<_>=pts.iter().enumerate().map(|(i,(x,y))|(u*x+v*y,i)).collect();
        values.sort_unstable();
        let span=u.abs()+v.abs();
        for part in values.windows(k){
            let diff=part[k-1].0-part[0].0;
            if den==0 || diff*den<num*span {
                num=diff;den=span;
                mask=part.iter().fold(0u64,|m,(_,i)|m|(1u64<<i));
            }
        }
    }
    let g=gcd(num,den);
    (num/g,den/g,mask)
}
fn main(){
    let mut s=String::new();
    if io::stdin().take(2049).read_to_string(&mut s).is_err()||s.len()>2048{
        eprintln!("invalid");std::process::exit(2)
    }
    let pts=parse(&s).unwrap_or_else(|e|{eprintln!("{e}");std::process::exit(2)});
    let k=if pts.len()==3{3}else{4};
    let (a,b,m)=best(&pts,k);
    println!("{a} {b} {m}");
}
