//! Input is only integer gap centers. A square has side 1.
//! Search line masks by normal sweeps and lens windows by a separate
//! linear-inequality elimination. All interval endpoints are inclusive.
use std::io::{self,Read};
use std::collections::BTreeSet;
type P=(i64,i64);
type Rect=[i64;4];
const WEST:i64 = -1348;
const ZONES:[Rect;7]=[
  [WEST,-1288,508,534],[-1288,-1228,496,520],[-1228,-1168,484,506],
  [-1168,-1108,472,492],[-1108,-1048,460,478],[-1048,-1019,454,464],
  [1245,1400,-108,-69]
];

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
    if out.len()!=62{return Err("expected 62 rows")}
    Ok(out)
}

fn wide(pts:&[P])->(u32,BTreeSet<u64>){
    let mut dirs=vec![(1,0),(0,1)];
    for(i,&(x,y)) in pts.iter().enumerate(){for &(a,b) in &pts[..i]{
        dirs.push((y-b,a-x));
    }}
    let mut best=0;
    let mut masks=BTreeSet::new();
    for (u,v) in dirs{
        let values:Vec<i64>=pts.iter().map(|(x,y)|u*x+v*y).collect();
        for &a in &values{
            let mut m=0u64;
            for(j,&b) in values.iter().enumerate(){
                if b>=a && b-a<=u.abs()+v.abs(){m|=1u64<<j;}
            }
            let size=m.count_ones();
            if size>best{masks.clear();best=size}
            if size==best{masks.insert(m);}
        }
    }
    (best,masks)
}
fn square(p:P)->Rect{[2*p.0-1,2*p.0+1,2*p.1-1,2*p.1+1]}

// A normal through the origin in direction space is (U,sign*V) with U,V>=0.
// Eliminate all constraints a*U + b*V <= 0, permitting verticals.
// Compare lower and upper bounds on V/U as exact fractions.
fn line(rects:&[Rect])->bool{
    for sign in [1,-1]{
        let(mut lo,mut hi)=((0,1),(1,0));
        let mut ok=true;
        for p in rects{for q in rects{
            let a=p[0]-q[1];
            let b=if sign>0{p[2]-q[3]}else{q[2]-p[3]};
            if a>0 && b>0{ok=false;break}
            if a>0 && a*lo.1 > -b*lo.0{lo=(a,-b)}
            if b>0 && -a*hi.1 < b*hi.0{hi=(-a,b)}
        }}
        if ok && lo.0*hi.1<=hi.0*lo.1{return true}
    }
    false
}
fn main(){
    let mut s=String::new();
    if io::stdin().take(2049).read_to_string(&mut s).is_err()||s.len()>2048{
        eprintln!("invalid");std::process::exit(2)
    }
    let pts=parse(&s).unwrap_or_else(|e|{eprintln!("{e}");std::process::exit(2)});
    let (best,masks)=wide(&pts);
    println!("maximum {best} {}",masks.len());
    if best!=4 || masks.len()!=1{return}
    let m=*masks.first().unwrap();
    let unused:Vec<_>=(0..62).filter(|i|(m>>i)&1==0).collect();
    println!("quartet {m}");
    let mut total=0;
    let mut through=0;
    for (a,&i) in unused.iter().enumerate(){
        for (b,&j) in unused[..a].iter().enumerate(){
            for &k in &unused[..b]{
                total+=1;
                let (p,q,r)=(square(pts[k]),square(pts[j]),square(pts[i]));
                if !line(&[p,q,r]){continue}
                through+=1;
                for (zone,rect) in ZONES.iter().enumerate(){
                    if line(&[p,q,r,*rect]){println!("window {zone} {k} {j} {i}");}
                }
            }
        }
    }
    println!("triples {total} {through}");
}
