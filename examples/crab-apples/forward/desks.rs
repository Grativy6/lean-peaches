use std::io::{self,Read};
use std::collections::{BTreeSet,BTreeMap};
type N=i64;
fn choose(n:N,k:N)->N {
    if k<0 || k>n {return 0}
    let mut a=vec![0;k as usize+1]; a[0]=1;
    for j in 1..=n { for p in (1..=j.min(k) as usize).rev() {a[p]+=a[p-1];} }
    a[k as usize]
}
fn bits(x:N)->N { 64-(x-1).leading_zeros() as N }
fn price(mask:N, sig:&[N],hist:&mut Vec<N>,k:usize){
    hist[k]+=1;
    let mut after=mask;
    while after!=0 {
        let i=after.trailing_zeros()as usize;
        after&=after-1;
        price(after & sig[i],sig,hist,k+1);
    }
}
fn restart(mut f:N,r:N)->Vec<N>{
    let mut steps=[[0;2];3];
    for a in 0..2 { for x in &mut steps { x[a]=f%3;f/=3; }}
    let label=|s:N|(r>>s)&1;
    let next=|s:N|{let [l,u]=steps[s as usize];(label(l),label(u))};
    let stable=(0..3).all(|s|(0..s).all(|t|label(s)!=label(t)||next(s)==next(t)));
    let mut out=Vec::new();
    for a in 0..9 {
        let restore=|s:N| if label(s)==0{a%3}else{a/3};
        let sound=(0..3).all(|s|label(s)==label(restore(s)));
        let safe=(0..3).all(|s|next(s)==next(restore(s)));
        out.extend([sound as N,stable as N,safe as N]);
    }
    out
}
fn solve(i:N,a:&[N],primes:&[bool])->Vec<N>{
    match (i,a){
      (4,&[x])=>{
        let mut table=BTreeMap::new();let mut good=true;
        for (idx,(decl,actual)) in [(1,1),(0,0),(1,0),(2,2)].iter().enumerate(){
            if let Some(old)=table.insert((*decl,(x>>idx)&1),*actual) {good&=old==*actual;}
        }
        vec![good as N,if good{3_i64.pow(6-table.len()as u32)}else{0},4-table.len()as N]
      },
      (16,&[k])=>{let lead=2+k-(k+1);let size=2*k+3;vec![lead+1,lead,size,((lead+1)*k<size)as N]},
      (18,&[n,k,r])=>{
        let count=if k<=r&&r<n{choose(n,k)}else{1};
        vec![count,bits(count),choose(n-k,r-k)]
      },
      (22,&[n,k])=>{
        let overlap=k-(2*k-n).max(0)+1;let row=choose(n,k);
        vec![overlap,row,bits(overlap),bits(row)]
      },
      (24,&[n,p])=>{
        let must=if p==0{1}else if p==n{1<<(p-1)}else{3<<(p-1)};
        let free=(1<<n)-1-must;
        let mut mask=free;let mut out=vec![];
        loop{out.push(must|mask);if mask==0{break}mask=(mask-1)&free;}
        out.reverse();out
      },
      (26,&[m,x,y])=>{
        let one=BTreeSet::from([x,y]);let two=BTreeSet::from([x*2%m,(x+y)%m,y*2%m]);
        let ok=!one.contains(&0)&&!two.contains(&0);
        let mut out=vec![ok as N,(ok&&!one.is_disjoint(&two))as N];
        out.extend(one.intersection(&two));out
      },
      (28,&[n,t])=>{
        if (t>>n)&1==0{return vec![0,0]}
        let first=(1..=n).find(|j|(((t>>j)^t)&1)==1);
        let width=first.map_or(0,|j|(1<<n)-(1<<(j-1)));
        let mut flips=1-(t&1);
        for j in 1..=n{if (t>>j)&1==0{flips+=1<<(j-1)}}
        vec![width,flips]
      },
      (31,&[n,x])=>{let len=x.count_ones()as N;let k=n-len;vec![k,k*(len+1),(k==1)as N]},
      (33,&[n])=>{let p=primes[n as usize];let s=(2..=50).any(|x|x*x==n&&primes[x as usize]);vec![p as N,(p||s)as N,s as N]},
      (55,&[n,k])=>vec![129-n,1+(k-n).max(0),(k<=n)as N],
      (56,&[f,r])=>restart(f,r),
      (123,&[m])=>{
        let last=(1_i64<<m)-1;
        let sig:Vec<N>=(1..=last).map(|x|
          (1..=last).filter(|y|x&y!=x&&x&y!=*y).map(|y|1<<(y-1)).sum()
        ).collect();
        let mut hist=vec![0;last as usize+1];
        price((1<<last)-1,&sig,&mut hist,0);
        while hist.last()==Some(&0){hist.pop();} hist
      },
      _=>panic!("unknown job"),
    }
}
fn main(){
    let id:N=std::env::args().nth(1).unwrap().parse().unwrap();
    let mut p=vec![true;2501];p[0]=false;p[1]=false;
    for x in 2..=50{if p[x]{for n in (x*x..=2500).step_by(x){p[n]=false}}}
    let mut input=String::new();io::stdin().read_to_string(&mut input).unwrap();
    for line in input.lines(){
        let nums:Vec<N>=line.split_whitespace().map(|x|x.parse().unwrap()).collect();
        println!("{}",solve(id,&nums,&p).iter().map(ToString::to_string).collect::<Vec<_>>().join(" "));
    }
}
