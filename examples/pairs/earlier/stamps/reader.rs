// Construct ranks in sorted order. For a clock, generate the numbers of
// penalties and explanations in each nonempty bucket. Count assignments by
// the subset of explanation indices already used and two endpoint scores.
use std::io::{self,Write};
type N=usize;
fn code(xs:&[N])->N{xs.iter().rev().fold(0,|s,&x|11*s+x)}
fn segment(l:N,h:N)->N{(1<<(h+1))-(1<<l)}
fn range(a:&[N],b:&[N])->N{
    let n=a.len();
    let mut low=0;
    let mut high=n;
    for i in 0..n{low=low.max((i+1).saturating_sub(b[i]));high=high.min(n+i-a[i]);}
    assert!(low<=high);
    segment(low,high)
}
fn ways(a:&[N],b:&[N])->N{
    let mut row=[0;6];row[0]=1;
    for i in 0..a.len(){
        let mut next=[0;6];let mut count=0;
        for j in 0..=a.len(){
            count+=row[j];
            if (a[i]..=b[i]).contains(&j){next[j]=count;}
        }
        row=next;
    }
    row.iter().sum()
}
fn ranks(n:N,v:&mut Vec<N>,out:&mut Vec<Vec<N>>){
    if v.len()==n{out.push(v.clone());return}
    for j in v.last().copied().unwrap_or(0)..=n{v.push(j);ranks(n,v,out);v.pop();}
}
fn choose(n:N,k:N)->N{let mut x=1;for j in 0..k{x=x*(n-j)/(j+1);}x}
fn emit(n:N,groups:&[(N,N)],out:&mut impl Write)->io::Result<()>{
    let(mut p,mut e)=(Vec::new(),Vec::new());
    let(mut a,mut b)=(Vec::new(),Vec::new());
    let mut variable=vec![];
    let mut size=1;
    for (t,&(x,y)) in groups.iter().enumerate(){
        size*=choose(x+y,x);
        if x>0&&y>0{variable.push(p.len()..p.len()+x);}
        for _ in 0..x{
            a.push(e.len());b.push(e.len()+y);p.push(t);
        }
        for _ in 0..y{e.push(t);}
    }
    let all=range(&a,&b);
    assert_eq!(ways(&a,&b),size);
    let mut atomic=0;
    for mask in 0..1<<variable.len(){
        let mut r=a.clone();
        for (j,bucket)in variable.iter().enumerate(){
            if mask>>j&1!=0{for i in bucket.clone(){r[i]=b[i];}}
        }
        atomic|=range(&r,&r);
    }
    let(x,y)=(code(&p),code(&e));
    writeln!(out,"1 {n} {x} {y} 0 {size} {all} {atomic}")?;
    let mut dp=[[[0u16;6];6];32];dp[0][0][0]=1;
    let full=(1<<n)-1;
    for used in 0usize..full{
        let i=used.count_ones()as N;
        for j in 0..n{
            if (used>>j)&1!=0{continue}
            let more=used|(1<<j);
            let win=N::from(p[i]<e[j]);let tied=N::from(p[i]==e[j]);
            for lo in 0..=i{for hi in lo..=i{
                dp[more][lo+win][hi+win+tied]+=dp[used][lo][hi];
            }}
        }
    }
    let mut check=0;
    for i in 0..=n{for j in i..=n{
        let count=dp[full][i][j];
        if count!=0{
            let mask=segment(i,j);
            check|=mask;
            writeln!(out,"2 {n} {x} {y} {mask} {count}")?;
        }
    }}
    assert_eq!(check,all);Ok(())
}
fn visit(n:N,x:N,y:N,v:&mut Vec<(N,N)>,out:&mut impl Write)->io::Result<()>{
    if x+y==0{return emit(n,v,out)}
    for a in 0..=x{for b in 0..=y{
        if a+b==0{continue}
        v.push((a,b));visit(n,x-a,y-b,v,out)?;v.pop();
    }}
    Ok(())
}
fn main()->io::Result<()>{
    let mut out=io::BufWriter::new(io::stdout().lock());
    for n in 0..=5{
        visit(n,n,n,&mut vec![],&mut out)?;
        let mut rs=vec![];ranks(n,&mut vec![],&mut rs);
        for a in &rs{for b in &rs{
            if (0..n).any(|i|a[i]>b[i]){continue}
            let count=ways(a,b);
            let all=range(a,b);let extremes=range(a,a)|range(b,b);
            writeln!(out,"0 {n} {} {} 0 {count} {all} {extremes}",code(a),code(b))?;
        }}
    }
    out.flush()
}
