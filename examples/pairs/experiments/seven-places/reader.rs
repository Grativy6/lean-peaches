// A physical reading is a sum of squares over repeated binary coordinates.
// The search below never computes the seven algebraic coefficients of a probe.
use std::collections::BTreeMap;
use std::io::{self,Write};

type Probe=[i32;4];
type Cuts=[i32;7];
type Row=[i32;7];
const PORCH:Probe=[1,2,-4,1];
const DUST:Probe=[1,7,-3,-5];
const P:Probe=[1,1,-1,-1];
const EDGES:[(usize,usize);6]=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)];
const SIDES:[u8;7]=[1,2,4,8,3,5,9];

fn meter(w:Probe, c:Cuts)->i32 {
    let mut value=0;
    for (bits,many) in SIDES.into_iter().zip(c) {
        assert!(many>=0);
        let mut h=0;
        for (i,v) in w.into_iter().enumerate() {
            if bits & (1<<i)!=0 { h+=v; }
        }
        value+=many*h*h;
    }
    value
}
fn signed(c:Cuts)->Row {
    let mut y=[0;7];
    for (i,(a,b)) in EDGES.into_iter().enumerate(){
        let mut w=[0;4];
        w[a]=1;
        w[b]=-1;
        y[i]=meter(w,c)*if i==0 || i==5 {1} else {-1};
    }
    y[6]=meter(P,c);
    assert_eq!(y.iter().sum::<i32>(),0);
    y
}

// Shift a single signed edge by 14 and let P absorb the balance.
fn lift(c:&mut Cuts, i:usize, by:i32){
    if i==6 {return;}
    let (a,b)=EDGES[i];
    let h=if i==0 || i==5 {by} else {-by};
    let bits=(1<<a)|(1<<b);
    let u=SIDES.iter().position(|&s|s==bits || s==15-bits).unwrap();
    c[a]+=h;
    c[b]+=h;
    c[u]-=h;
}
fn witness(i:usize,j:usize)->(Cuts,Cuts) {
    // Solve for the missing singleton count by trying the possible shapes.
    let mut found=None;
    for h in 0..=800 {
        let l=[21,21,h,21,21,21,21];
        let mut r=l;
        lift(&mut r,i,-7);
        lift(&mut r,j,7);
        if r.iter().all(|x|*x>=0) && meter(PORCH,l)==meter(DUST,r){
            assert!(found.replace((l,r)).is_none());
        }
    }
    found.unwrap()
}
fn explore(w:Probe, moves:i32, library:&mut BTreeMap<Probe,i32>) {
    if w.iter().find(|x|**x!=0).is_some_and(|&v|v>0)
       && (2..=4).all(|d|w.iter().any(|&v|v%d!=0)) {
        library.entry(w).and_modify(|k|*k=(*k).min(moves)).or_insert(moves);
    }
    if moves<4 {
        for i in 0..4 {
            for j in 0..4 {
                if i==j {continue;}
                let mut u=w;
                u[i]+=1;
                u[j]-=1;
                explore(u,moves+1,library);
            }
        }
    }
}

// Each level holds the pairs already tied at least r times.
// Visit original directions in order, including distinct ones with equal masks.
fn plans(masks:&[u32], left:usize, m:usize, levels:[u32;5], distinct:bool)->u64 {
    if left==0 {return 1;}
    let mut total=0;
    for (i,&v) in masks.iter().enumerate(){
        if levels[m]&v!=0 {continue;}
        if left==1 {total+=1; continue;}
        let mut next=levels;
        for r in 1..=m {next[r]|=levels[r-1]&v;}
        total+=plans(&masks[i+usize::from(distinct)..],left-1,m,next,distinct);
    }
    total
}

// With six single-edge directions it is cheap to enumerate the actual
// multiplicities, including the ones that do not meet the separation.
fn singles(masks:&[u32], left:usize, d:usize, hits:[usize;6])->u64 {
    const TO_P:[usize;6]=[5,10,14,17,19,20];
    let mut total=0;
    let last=masks.len()==1;
    for many in (if last {left} else {0})..=left {
        let mut now=hits;
        for (edge,bit) in TO_P.into_iter().enumerate(){
            if masks[0]&(1<<bit)==0 {now[edge]+=many;}
        }
        if last {
            total+=u64::from(now.into_iter().all(|v|v>=d));
        } else {
            total+=singles(&masks[1..],left-many,d,now);
        }
    }
    total
}

fn main()->io::Result<()> {
    let mut out=io::BufWriter::new(io::stdout().lock());
    let mut worlds=Vec::new();
    for i in 0..7 {
        for j in 0..7 {
            if i==j {continue;}
            let (l,r)=witness(i,j);
            let (a,b)=(signed(l),signed(r));
            let mut raw=a;
            raw[i]-=14;
            let mut other=b;
            other[j]-=14;
            assert_eq!(raw,other);
            assert_ne!(a[..6],b[..6]);
            write!(out,"0 {i} {j} 0 0")?;
            for x in raw.into_iter().chain([meter(PORCH,l)]).chain(a).chain(b) {write!(out," {x}")?;}
            writeln!(out)?;
            worlds.push((i,j,l,r));
        }
    }
    let mut lib=BTreeMap::new();
    explore([0;4],0,&mut lib);
    let mut records=Vec::new();
    for (w,k) in lib {
        let mut grid=[[false;7];7];
        let mut readings=Vec::new();
        for &(i,j,l,r) in &worlds {
            let (x,y)=(meter(w,l),meter(w,r));
            grid[i][j]=x==y;
            readings.extend([x,y]);
        }
        let mut mask=0;
        let mut bit=1;
        for i in 0..7 {
            for j in i+1..7 {
                assert_eq!(grid[i][j],grid[j][i]);
                if grid[i][j] {mask|=bit;}
                bit<<=1;
            }
        }
        records.push((k,mask));
        write!(out,"1 {} {} {} {} {k} {mask}",w[0],w[1],w[2],w[3])?;
        for x in readings {write!(out," {x}")?;}
        writeln!(out)?;
    }
    for k in 1..=4 {
        let masks:Vec<u32>=records.iter().filter(|(cost,_)|*cost<=k).map(|x|x.1).collect();
        for d in 1..=5 {
            for n in d..=6*d {
                let mut levels=[0;5];
                levels[0]=(1<<21)-1;
                let count=if k==1 {singles(&masks,n,d,[0;6])}
                          else {plans(&masks,n,n-d,levels,false)};
                if count>0 {
                    let distinct=if k==1 {u64::from(n==6)} else {plans(&masks,n,n-d,levels,true)};
                    writeln!(out,"2 {k} {d} {} 0 0 0",n-1)?;
                    writeln!(out,"2 {k} {d} {n} 0 {count} {distinct}")?;
                    break;
                }
            }
        }
    }
    out.flush()
}
