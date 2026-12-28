// Local score updates. The permutation of the list is never constructed here.
use std::io::{self,Write};
type N=usize;
type V=i64;
fn best(row:&[V])->(N,V){
    let mut mask=1;
    let mut high=row[0];
    for(i,&w)in row.iter().enumerate().skip(1){
        if w>high{mask=0;high=w;}
        if w==high{mask|=1<<i;}
    }
    (mask,high)
}
fn test(kind:N,code:N,i:N,j:N,reverse:N,out:&mut impl Write)->io::Result<()>{
    let (n,base) = if kind==1{(6,7)}else{(3,9)};
    let mut old=vec![0;n+1];let mut digits=code;
    for t in 1..=n{
        old[t]=old[t-1]+(digits%base)as V-(base/2)as V;
        digits/=base;
    }
    let mut new=old.clone();
    for x in if reverse==0{[i,j]}else{[j,i]}{
        new[x]=new[x-1]+new[x+1]-new[x];
    }
    let (p,a)=best(&old);
    let (q,b)=best(&new);
    let(d,h,w)=(old[i]-new[i],new[j]-old[j],b-a);
    writeln!(out,"{kind} {code} {i} {j} {reverse} {p} {q} {a} {b} {d} {h} {w}")
}
fn main()->io::Result<()>{
    let mut out=io::BufWriter::new(io::stdout().lock());
    for k in 3..=130{
        let total=4*(k+1);
        writeln!(out,"0 {k} 0 0 0 1 1 {k} 2 1 {total}")?;
        writeln!(out,"0 {k} 1 0 0 {k} 1 {k} 2 3 {total}")?;
    }
    for code in 0..7usize.pow(6){test(1,code,2,5,0,&mut out)?;}
    for code in 0..9usize.pow(3){for i in [1,2]{for r in 0..=1{
        test(2,code,i,3-i,r,&mut out)?;
    }}}
    // Predict the whole family from the two reported changes alone.
    for d in 2i64..=40{for h in 2i64..=40{
        let (x,z)=(d/2,h/2);
        let c=((d.max(h))+1)/2;
        let n=2*c+4;
        let total=c*n+1+(2*x-d)+(2*z-h);
        let messages=x+z-1;
        for label in 0..messages{
            let w=label-x+1;let a=1+x;let b=a+w;
            writeln!(out,"3 {d} {h} {w} 0 {c} {n} {total} {a} {b} {label} {messages}")?;
        }
    }}
    for d in 1i64..=24{for h in 1i64..=24{
        let c=d+h;
        for w in -((d-1)/2)..=((h-1)/2){
            let a=d+w;let b=a+w;let total=3*c+d-h+3*w;
            writeln!(out,"4 {d} {h} {w} 0 {c} {total} {a} {b}")?;
        }
    }}
    out.flush()
}
