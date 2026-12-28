// Work with actual binary coordinate groups. Use only the first six or seven
// numbers when grouping indistinguishable packets. No algebraic column table.
use std::collections::{BTreeMap,BTreeSet};
use std::io::{self,Write};

type Probe = [i64;4];
type Cuts = [i64;7];
const L:i64=2_489_716_429_200;
const A:Probe=[1,2,-4,1];
const B:Probe=[1,7,-3,-5];
const P:Probe=[1,1,-1,-1];
const EDGES:[(usize,usize);6]=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)];
const GROUPS:[u8;7]=[1,2,4,8,3,5,9];

fn measure(t:Cuts,w:Probe)->i64 {
    let mut out=0;
    for (n,side) in t.into_iter().zip(GROUPS) {
        assert!(n>=0);
        let mut s=0;
        for (j,z) in w.into_iter().enumerate() {
            if side & (1<<j)!=0 {s+=z;}
        }
        out+=n*s*s;
    }
    out
}
fn readings(t:Cuts)->[i64;7] {
    let mut out=[0;7];
    for (i,(l,r)) in EDGES.into_iter().enumerate() {
        let mut w=[0;4];
        w[l]=1;
        w[r]=-1;
        out[i]=measure(t,w);
    }
    out[6]=measure(t,P);
    out
}
fn adjust(mut t:Cuts,site:usize,h:i64)->Cuts {
    if site<6 {
        let (l,r)=EDGES[site];
        let side=(1<<l)|(1<<r);
        let j=GROUPS.iter().position(|&v|v==side || v==15-side).unwrap();
        let by=if site==0 || site==5 {h} else {-h};
        t[l]+=by;
        t[r]+=by;
        t[j]-=by;
    }
    t
}
struct Pair { old:[i64;8], left:Cuts, right:Cuts }
fn solve(t:Cuts,i:usize,j:usize,short:bool)->Option<Pair> {
    let diff=|h|measure(adjust(t,i,h),A)-measure(adjust(t,j,h),B);
    // Direct lengths are linear in the coordinate counts. Interpolate.
    let v=diff(0);
    let slope=diff(1)-v;
    assert_ne!(slope,0);
    if v%slope!=0 {assert!(short);return None;}
    let h=-v/slope;
    if short && h!= -1 {return None;}
    let left=adjust(t,i,h);
    let right=adjust(t,j,h);
    let (x,y)=(readings(left),readings(right));
    let mut old=[0;8];
    old[..7].copy_from_slice(&readings(t));
    old[6]-=2*h;
    old[7]=measure(left,A);
    assert_eq!(old[7],measure(right,B));
    assert_ne!(x[..6],y[..6]);
    for s in 0..7 {
        assert_eq!(x[s]!=old[s],s==i);
        assert_eq!(y[s]!=old[s],s==j);
    }
    Some(Pair{old,left,right})
}
fn directions()->BTreeMap<Probe,usize>{
    let mut frontier=BTreeSet::from([[0;4]]);
    let mut book=BTreeMap::new();
    for k in 1..=4 {
        let mut next=BTreeSet::new();
        for w in frontier {
            for (a,b) in EDGES {
                for s in [-1,1] {
                    let mut v=w;
                    v[a]+=s;
                    v[b]-=s;
                    next.insert(v);
                    if v.iter().find(|z|**z!=0).is_some_and(|&z|z>0)
                       && (2..=4).all(|h|v.iter().any(|z|z%h!=0)) {
                        book.entry(v).or_insert(k);
                    }
                }
            }
        }
        frontier=next;
    }
    book
}

// One DP per visible prefix. Each base-six digit tells how many times the
// two physical worlds in that position have differed, saturated at five.
// Increasing states allow repeats of the current direction only. Keep the
// cheapest path to each state and count all witnesses of that length.
fn prices(masks:&[u64], members:&[usize])->[(usize,u64);5]{
    let size=6usize.pow(members.len() as u32);
    let mut best=vec![(usize::MAX,0u64);size];
    best[0]=(0,1);
    for mask in masks {
        for z in 0..size {
            let (n,ways)=best[z];
            if ways==0 {continue;}
            let mut to=z;
            let mut radix=1;
            for &idx in members {
                if mask&(1<<idx)!=0 && (z/radix)%6<5 {to+=radix;}
                radix*=6;
            }
            if to==z {continue;}
            if best[to].0>n+1 {best[to]=(n+1,ways);}
            else if best[to].0==n+1 {best[to].1+=ways;}
        }
    }
    let mut out=[(usize::MAX,0u64);5];
    for (state,(cost,count)) in best.into_iter().enumerate(){
        if count==0 {continue;}
        let mut v=state;
        let mut low=5;
        for _ in members {low=low.min(v%6);v/=6;}
        for r in &mut out[..low] {
            if r.0>cost {*r=(cost,count);}
            else if r.0==cost {r.1+=count;}
        }
    }
    out
}

// With just six visible entries every one of the 42 packets below remains
// live. For length alone we may discard masks dominated by another mask.
const ALL:u64=(1<<42)-1;
fn early(masks:&[u64],d:usize)->usize{
    let mut v=masks.to_vec();
    v.sort_unstable();
    v.dedup();
    let keep:Vec<_>=v.iter().copied().filter(|x|!v.iter().any(|y|x!=y && x&y==*x)).collect();
    let mut suffix=vec![0;keep.len()+1];
    for i in (0..keep.len()).rev(){suffix[i]=suffix[i+1]|keep[i];}
    fn can(v:&[u64],suffix:&[u64],left:usize,d:usize,hit:[u64;6])->bool{
        if hit[d]==ALL {return true;}
        if left==0 || hit[d]|suffix[0]!=ALL || (left<d && hit[d-left]!=ALL){return false;}
        for (i,&mask) in v.iter().enumerate(){
            let mut updated=hit;
            for p in 1..=d {updated[p]|=hit[p-1]&mask;}
            if updated!=hit && can(&v[i..],&suffix[i..],left-1,d,updated){return true;}
        }
        false
    }
    let mut hit=[0;6];hit[0]=ALL;
    (d..=6*d).find(|&n|can(&keep,&suffix,n,d,hit)).unwrap()
}

fn histograms(patterns:&[usize])->[[u64;16];3]{
    // Each column records the set of Q values where at least one, two or
    // three hits have been accumulated. Count choices including repetitions.
    let mut dp=[[0u64;4096];5];
    dp[0][0]=1;
    for &m in patterns {
        for n in 0..4 {
            for state in 0..4096 {
                let count=dp[n][state];
                if count==0 {continue;}
                let next=state|m|((state & (m|(m<<4)))<<4);
                dp[n+1][next]+=count;
            }
        }
    }
    let mut out=[[0u64;16];3];
    for z in 0..4096 {
        out[0][z>>8]+=dp[3][z];
        out[1][z>>8]+=dp[4][z];
        out[2][(z>>4)&15]+=dp[3][z];
    }
    out
}
fn main()->io::Result<()> {
    let mut out=io::BufWriter::new(io::stdout().lock());
    let mut all=Vec::new();
    let mut tiny=Vec::new();
    for (model,seed) in [[L,L,19*L,L,L,L,L],[1,1,20,1,1,2,1]].into_iter().enumerate(){
        for i in 0..7 {
            for j in 0..7 {
                if i==j {continue;}
                if let Some(pair)=solve(seed,i,j,model==1){
                    write!(out,"0 {model} {i} {j} 0")?;
                    for x in pair.old.into_iter().chain(readings(pair.left)).chain(readings(pair.right)){
                        write!(out," {x}")?;
                    }
                    writeln!(out)?;
                    if model==0 {all.push(pair);} else {tiny.push(pair);}
                }
            }
        }
    }
    assert_eq!(all.len(),42);
    assert_eq!(tiny.len(),4);
    tiny.sort_by_key(|p|p.old[7]);
    let mut prefixes=BTreeMap::<i64,Vec<usize>>::new();
    for (i,p) in all.iter().enumerate(){
        assert_eq!(p.old[..6],all[0].old[..6]);
        prefixes.entry(p.old[6]).or_default().push(i);
    }
    let mut entries=Vec::new();
    let mut patterns=Vec::new();
    for (w,k) in directions(){
        let mut mask=0u64;
        for (idx,p) in all.iter().enumerate(){
            if measure(p.left,w)!=measure(p.right,w){mask|=1<<idx;}
        }
        entries.push((k,mask));
        write!(out,"1 {} {} {} {} {k} {mask}",w[0],w[1],w[2],w[3])?;
        let mut pattern=0;
        for (j,p) in tiny.iter().enumerate(){
            let a=measure(p.left,w);
            let b=measure(p.right,w);
            write!(out," {a} {b}")?;
            if a!=b {pattern|=1<<j;}
        }
        writeln!(out)?;
        if k<=2 {patterns.push(pattern);}
    }
    for k in 1..=4 {
        let masks:Vec<u64>=entries.iter().filter(|r|r.0<=k).map(|r|r.1).collect();
        let mut worst=[0;6];
        for (p,members) in &prefixes {
            let token=(-2*L)/(*p-26*L);
            for (i,(n,total)) in prices(&masks,members).into_iter().enumerate(){
                let d=i+1;
                writeln!(out,"2 {k} {token} {d} 0 {n} {total}")?;
                worst[d]=worst[d].max(n);
            }
        }
        let six:Vec<_>=(0..=5).map(|d|early(&masks,d)).collect();
        assert_eq!(masks.iter().fold(0,|a,v|a|v),ALL);
        for d in 1usize..=5 {
            for s in 0..=5 {
                let need=d.saturating_sub(s);
                writeln!(out,"3 {k} {d} {s} 0 {} {} {d}",six[need],worst[need])?;
            }
        }
    }
    for ((n,s),counts) in [(3,0),(4,0),(3,1)].into_iter().zip(histograms(&patterns)){
        for (m,h) in counts.into_iter().enumerate(){
            writeln!(out,"4 {n} {s} {m} 0 {h}")?;
        }
    }
    out.flush()
}
