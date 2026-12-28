//! Four closed squares. Price support at each center by eliminating the direction variable.
//! Work over the full diamond of normals |u|+|v|=1 using only integer products.
use std::io::{self,Read,Write};
type P=(i64,i64);
fn minus(p:P,q:P)->P{(p.0-q.0,p.1-q.1)}
fn depth(p:P,others:[P;3])->(i64,i64){
    let r=others.map(|z|minus(p,z));
    let mut best=(1_000_000i64,1i64);
    // In a quadrant each of the three lower bounds is affine in |u|.
    // Inspect 0, 1 and each meeting of two lower bounds.
    for i in [-1,1]{
        for j in [-1,1]{
            let line=r.map(|(x,y)|(i*x-j*y,j*y));
            let mut offer=|a:i64,b:i64|{
                let cost=line.iter().map(|&(m,c)|m*a+c*b).max().unwrap();
                if cost*best.1<best.0*b{best=(cost,b);}
            };
            offer(0,1);offer(1,1);
            for s in 0..3{
                let t=(s+1)%3;
                let mut a=line[s].1-line[t].1;
                let mut b=line[t].0-line[s].0;
                if b<0{a= -a;b= -b;}
                if b>0&&a>=0&&a<=b{offer(a,b);}
            }
        }
    }
    best
}
fn proper(a:P,b:P,c:P)->bool{
    let (x,y)=minus(a,b);let (u,v)=minus(c,b);x*v!=y*u
}
fn parallelogram(xs:[P;4])->bool{
    if !proper(xs[0],xs[1],xs[2]){return false}
    for k in 1..4{
        let i=1+k%3;let j=1+i%3;
        if minus(xs[0],xs[i])==minus(xs[j],xs[k]){return true}
    }
    false
}
fn class(xs:[P;4])->(u8,i64,i64){
    for i in 0..4{
        let (x,y)=depth(xs[i],[xs[(i+1)%4],xs[(i+2)%4],xs[(i+3)%4]]);
        if x>0{
            let (mut a,mut b)=(x,y);
            while b>0{(a,b)=(b,a%b);}
            return (i as u8,x/a,y/a)
        }
    }
    (if parallelogram(xs){5}else{4},0,1)
}
fn main()->io::Result<()>{
    let mut bytes=Vec::new();
    io::stdin().lock().take(4_100_001).read_to_end(&mut bytes)?;
    let fail=||io::Error::new(io::ErrorKind::InvalidInput,"bad table");
    if bytes.is_empty()||bytes.len()>4_100_000{return Err(fail())}
    let n=bytes[0] as usize;
    if n==0||bytes.len()<1+4*n||(bytes.len()-1)%4!=0{return Err(fail())}
    let mut points=Vec::with_capacity(n);
    for p in bytes[1..1+4*n].chunks_exact(4){
        points.push((i16::from_le_bytes([p[0],p[1]])as i64,i16::from_le_bytes([p[2],p[3]])as i64));
    }
    let body=&bytes[1+4*n..];
    if body.iter().any(|&x|x as usize>=n){return Err(fail())}
    let mut out=io::BufWriter::new(io::stdout().lock());
    for q in body.chunks_exact(4){
        let p=|j:usize|points[q[j]as usize];
        let (tag,num,den)=class([p(0),p(1),p(2),p(3)]);
        out.write_all(&[tag])?;
        out.write_all(&u64::try_from(num).map_err(|_|fail())?.to_le_bytes())?;
        out.write_all(&u32::try_from(den).map_err(|_|fail())?.to_le_bytes())?;
    }
    out.flush()
}
