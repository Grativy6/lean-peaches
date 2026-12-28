// Arithmetic for aligned orbits, separating phases for posted clocks,
// and common subsequences plus minimum independent covers for missing times.
use std::io::{self,Write};
type N=usize;
fn gcd(mut a:N,mut b:N)->N{while b>0{(a,b)=(b,a%b);}a}
fn bad(n:N,g:N,k:N)->N{
    // A naive label is the desired offset only in blocks beginning at a multiple of k.
    n-g*(0..n/g).filter(|q|q*g%k==0).count()
}
fn required(n:N,ts:&[N],e:N)->N{
    let mut cuts=vec![0];
    for &t in ts{if t%n!=0{cuts.push(n-t%n);}}
    cuts.push(n);cuts.sort_unstable();
    let jump=(1+e).min(cuts.len()-1);
    (0..cuts.len()-jump).map(|i|cuts[i+jump]-cuts[i]).max().unwrap()
}
fn keep(n:N,ts:&[N],i:N,j:N)->N{
    // Common readings of two sorted records, retaining multiplicity.
    let (mut a,mut b,mut kept)=(0,0,0);
    while a<ts.len()&&b<ts.len(){
        let (x,y)=((i+ts[a])/n,(j+ts[b])/n);
        if x==y{kept+=1;}
        if x<=y{a+=1;}
        if x>=y{b+=1;}
    }
    kept
}
fn cheapest(n:N,mask:N)->(N,N,N){
    let ts:Vec<_>=(0..2*n).filter(|i|mask>>i&1!=0).collect();
    let mut edges=vec![0usize;n];
    let mut code=0usize;
    for i in 0..n{for j in 0..i{
        if keep(n,&ts,i,j)+1>=ts.len(){
            edges[i]|=1<<j;edges[j]|=1<<i;code|=1<<(i*n+j);
        }
    }}
    let independent:Vec<N>=(1..1<<n).filter(|s|(0..n).all(|i|s>>i&1==0||edges[i]&s==0)).collect();
    let mut price=vec![n;1<<n];price[0]=0;
    for s in 1..price.len(){
        for &v in &independent{price[s]=price[s].min(1+price[s&!v]);}
    }
    let digit=(1..=n).find(|k|(0..n).all(|i|(0..i).all(|j|edges[i]>>j&1==0||(i-j)%k!=0))).unwrap();
    (code,price[(1<<n)-1],digit)
}
fn main()->io::Result<()>{
    let mut out=io::BufWriter::new(io::stdout().lock());
    for n in 0..=32{
        for g in 1..=32{
            let k=n.min(g);
            let bits=(0..=5).find(|b|1<<b>=k).unwrap();
            writeln!(out,"0 {n} {g} 0 0 {k} {bits}")?;
        }
    }
    for n in 1..=32{
        for s in 0..=2*n{
            let d=gcd(n,s);let p=n/d;
            let base=if p==1{0}else{(p-1)*(s/d-1)/2};
            for i in 0..n{
                let sum=base+i/d;let start=i/d*d;
                writeln!(out,"1 {n} {s} {i} 0 {p} {d} {sum} {base} {start}")?;
            }
        }
    }
    for n in 1..=24{for s in 0..=n{for u in s+1..=n{
        let (a,b)=(gcd(n,s),gcd(n,u));let k=a.max(b);
        let wrong=bad(n,a,k)+bad(n,b,k);
        writeln!(out,"2 {n} {s} {u} 0 {k} {wrong}")?;
    }}}
    for n in 1..=11{
        for mask in 0..1<<n{
            let ts:Vec<_>=(0..n).filter(|i|mask>>i&1!=0).collect();
            for e in 0..=2{
                let k=required(n,&ts,e);
                writeln!(out,"3 {n} {mask} {e} 0 {k}")?;
            }
        }
    }
    for n in 1..=16{for s in 1..=n{
        if n%s!=0{continue}
        for turns in 1..=3{for e in 0..=2{
            // Every block boundary is sampled once per turn. Hiding the
            // times lets independent erasures at the two ends overlap.
            let posted=n.min(s*(1+e/turns));
            let secret=n.min(s*(1+e));
            writeln!(out,"4 {n} {s} {turns} {e} {posted} {secret}")?;
        }}
    }}
    for n in 1..=5{for mask in 1..1<<(2*n){
        let (code,k,digit)=cheapest(n,mask);
        writeln!(out,"5 {n} {mask} 1 0 {code} {k} {digit}")?;
    }}
    out.flush()
}
