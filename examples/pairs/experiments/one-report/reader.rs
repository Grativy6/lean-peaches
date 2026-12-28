// Another route to the answers: signed inequalities between cuts.
// The table is small enough to close every pair in turn.
use std::io::{self,Write};

type Edge=(usize,usize,usize,usize);
fn id((x,y,l,u):Edge)->usize{1+(((x*8+y)*8+l)*8+u)}
fn sections(n:usize)->Vec<Vec<Edge>>{
    let mut out=vec![];
    for j in 1..=n{
        for i in 0..j{
            let mut group=vec![];
            for u in 0..=j-i{for l in 0..=u{group.push((i,j,l,u));}}
            group.sort_by_key(|&r|id(r));out.push(group);
        }
    }
    out
}
fn solve(n:usize,read:&[Edge])->(i64,i64,i64,i64,i64){
    let mut d=[[0i64;6];6];
    for (i,row)in d.iter_mut().enumerate().take(n+1){
        for (j,t)in row.iter_mut().enumerate().take(n+1){
            *t=j.saturating_sub(i)as i64; // all paths using neighboring cuts
        }
    }
    for &(i,j,l,u) in read{
        d[i][j]=d[i][j].min(u as i64);
        d[j][i]=d[j][i].min(-(l as i64));
    }
    for k in 0..=n{
        for i in 0..=n{for j in 0..=n{d[i][j]=d[i][j].min(d[i][k]+d[k][j]);}}
        if (0..=n).any(|i|d[i][i]<0){return (0,-1,-1,0,0);}
    }
    let mut mask=0;
    for k in -d[n][0]..=d[0][n]{
        mask|=1<<k;
        // Construct the pointwise largest prefix with this endpoint.
        let h=|i:usize|d[0][i].min(k+d[n][i]);
        assert_eq!((h(0),h(n)),(0,k));
        for i in 0..n{assert!((0..=1).contains(&(h(i+1)-h(i))));}
        for &(i,j,l,u) in read{assert!((l as i64..=u as i64).contains(&(h(j)-h(i))));}
    }
    let(mut late,mut early)=(0,0);
    let(mut lower,mut upper,mut ord)=(0,0,0);
    for i in 0..n{
        late|=(d[i][0]-d[i+1][0])<<i;
        early|=(d[0][i+1]-d[0][i])<<i;
        for j in i+1..=n{
            lower|=(-d[j][i])<<(3*ord);upper|=d[i][j]<<(3*ord);
            ord+=1;
        }
    }
    (mask,late,early,lower,upper)
}
fn emit(kind:usize,n:usize,r:&[Edge],out:&mut impl Write)->io::Result<()>{
    let mut key=[0;3];
    for (j,&z)in r.iter().enumerate(){key[j]=id(z);}
    key[..r.len()].sort_unstable();
    let [i,j,k]=key;
    let (a,b,c,d,e)=solve(n,r);
    writeln!(out,"{kind} {n} {i} {j} {k} {a} {b} {c} {d} {e}")
}
fn extend(n:usize,r:&mut Vec<Edge>,left:&[Vec<Edge>],out:&mut impl Write)->io::Result<()>{
    emit(0,n,r,out)?;
    if r.len()<3{
        for (x,g)in left.iter().enumerate(){
            for &z in g{r.push(z);extend(n,r,&left[x+1..],out)?;r.pop();}
        }
    }
    Ok(())
}
fn main()->io::Result<()>{
    let mut out=io::BufWriter::new(io::stdout().lock());
    for n in 0..=5{
        let spans=sections(n);extend(n,&mut vec![],&spans,&mut out)?;
        for group in &spans{for (x,&a)in group.iter().enumerate(){
            for &b in &group[x..]{emit(1,n,&[a,b],&mut out)?;}
        }}
        for i in 0..=n{for k in 0..=1{emit(1,n,&[(i,i,k,k)],&mut out)?;}}
    }
    for n in 2..=12{
        let star=2|(1i64<<(n-1));let gap=1|(1i64<<n);
        writeln!(out,"2 {n} 0 0 0 {star} 2")?;
        writeln!(out,"2 {n} 1 0 0 {gap} 2")?;
    }
    out.flush()
}
