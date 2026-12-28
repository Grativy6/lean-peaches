// Start at the observed counters, count the compatible original books
// and rosters combinatorially, then recover the requested answers.
use std::io::{self,Write};
type N=usize;
fn choose(n:N,k:N)->N{
    if k>n{return 0}
    let mut r=1;
    for i in 0..k.min(n-k){r=r*(n-i)/(i+1);}
    r
}
// Counts in the square after replacing (x,y) by (x+y,x-y).
fn height(d:N,n:N)->N{n.min(1+d)}
fn best(d:N,n:N)->N{
    let h=height(d,n);
    (0..=2*(h-1)).map(|shift|
        (0..h).map(|y|(d+1).saturating_sub((2*y).abs_diff(shift))).sum::<N>()
    ).max().unwrap()
}
// Collapse y by repeated blocks of h rows. In an odd block wrap the
// starting offset back by one after each complete block.
fn tag(d:N,n:N,m:N,x:N,y:N)->N{
    let h=height(d,n);
    let (rounds,j)=(y/h,y%h);
    if h%2==1{
        let per=(2*(d+1)-h)%m;
        (x%m+per*j+m-rounds%m)%m
    }else{
        let half=h/2;
        let ring=m/half;
        let base=(j%half)*ring;
        base+(x+if j>=half{ring/2}else{0})%ring
    }
}
fn read(d:N,n:N,m:N,s:N,g:N,f:N,id:N)->Option<(N,N,N,N)>{
    if g>d||g>=n||f+g>n||id>=m{return None}
    let mut ans=None;
    for k in 0..=g{
        for j in 0..=d-g{
            if tag(d,n,m,s+j,f+k)!=id{continue}
            assert!(ans.is_none());
            let fields=N::from(j==0)+2*N::from(k>0)+4*N::from(f*n<(f+k)*(n-g));
            let count=choose(s+j,s)*choose(n,g)*choose(n-g,f)*choose(g,k);
            ans=Some((j,k,fields,count));
        }
    }
    ans
}
fn bijective(d:N,n:N,m:N,a:N,b:N)->bool{
    let h=height(d,n);let center=h/2;
    let mut used=vec![false;m];
    for x in 0..=d{for y in 0..h{
        if !(center..=d+center).contains(&(x+y))||x+center<y||x+center>y+d{continue}
        let key=(a*x+b*y)%m;
        if used[key]{return false}
        used[key]=true;
    }}
    used.iter().all(|b|*b)
}
// Test whole rectangles of possible shortages at all allowed blank counts.
fn separates(d:N,n:N,m:N,a:N,b:N)->bool{
    for g in 0..height(d,n){
        let mut used=vec![false;m];
        for lost in 0..=d-g{for hidden in 0..=g{
            let key=(a*lost+b*hidden)%m;
            if used[key]{return false}
            used[key]=true;
        }}
    }
    true
}
fn main()->io::Result<()>{
    let mut out=io::BufWriter::new(io::stdout().lock());
    for n in 1..=43{for d in 0..=40{
        let m=best(d,n);
        writeln!(out,"1 {d} {n} 0 0 0 0 {m}")?;
        for y in 0..=n{
            let [p,q,r,t]=[0,1,7,523].map(|x|tag(d,n,m,x,y));
            assert!(p<m&&q<m&&r<m&&t<m);
            writeln!(out,"2 {d} {n} {y} 0 0 0 {p} {q} {r} {t}")?;
        }
        if n<=6&&d<=6{
            for f in 0..=n{for g in 0..=n-f{for s in [0,2,7]{for id in 0..=m{
                match read(d,n,m,s,g,f,id){
                    Some((j,k,fields,count))=>
                        writeln!(out,"0 {d} {n} {s} {g} {f} {id} {j} {k} {fields} {count}")?,
                    None=>writeln!(out,"0 {d} {n} {s} {g} {f} {id} -1 -1 -1 0")?,
                }
            }}}}
        }
        if n<=10&&d<=8{
            for b in 0..m{for a in 0..m{
                let full=N::from(bijective(d,n,m,a,b));
                let ok=N::from(separates(d,n,m,a,b));
                writeln!(out,"3 {d} {n} {a} {b} 0 0 {full} {ok}")?;
            }}
        }
    }}
    out.flush()
}
