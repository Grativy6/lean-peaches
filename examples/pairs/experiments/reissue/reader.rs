// A label can be dedicated to a returning identity or kept for singletons.
// Work in preserved physical reports. No threshold or minimax formula here.
use std::io::{self,Write};
type Arr=[usize;18];
const INF:usize=1_000_000;

fn partitions(n:usize,left:usize,cap:usize,used:&mut Vec<usize>,output:&mut Vec<Vec<usize>>){
    if left==0{output.push(used.clone());return;}
    for size in 1..=left.min(cap){
        if used.len()<n{
            used.push(size);
            partitions(n,left-size,size,used,output);
            used.pop();
        }
    }
}
fn choose(n:usize,k:usize)->usize {
    let mut v=1;
    for j in 1..=k.min(n-k){v=v*(n+1-j)/j;}
    v
}

// Split each nonempty group independently. A path represents the product
// of its binomial counts of actual test subsets. best[j] is the most old
// reports preserved with j labels dedicated among the groups already seen.
struct Stats {
    n:usize, worst:[Arr;18], hist:Arr
}
impl Stats {
    fn events(&mut self,g:&[usize],i:usize,r:usize,mult:usize,best:&Arr){
        if i==g.len(){
            for k in g.len().max(r+1)..=self.n {
                let from=r.saturating_sub(k-g.len());
                let saved=*best[from..=r.min(g.len())].iter().max().unwrap();
                let c=self.n-saved;
                self.worst[k][r]=self.worst[k][r].max(c);
                if (self.n,k,r)==(17,13,8){self.hist[c]+=mult;}
            }
            return;
        }
        for a in 0..=g[i] {
            let mut next=[0;18];
            for j in 0..=i{
                next[j]=next[j].max(best[j]+g[i]-a);
                next[j+1]=next[j+1].max(best[j]+usize::from(a>0));
            }
            self.events(g,i+1,r+a,mult*choose(g[i],a),&next);
        }
    }
}
fn census(n:usize,parts:&[Vec<usize>],out:&mut impl Write)->io::Result<()>{
    let mut store=Vec::new();
    let mut rank=0;
    for g in parts{
        let mut row=Stats{n,worst:[[0;18];18],hist:[0;18]};
        row.events(g,0,0,1,&[0;18]);
        if n==17 && g.len()<=13 {
            assert_eq!(row.hist.iter().sum::<usize>(),24310);
            write!(out,"3 {rank} 0 0 0")?;
            for i in 0..13{write!(out," {}",g.get(i).unwrap_or(&0))?;}
            for count in row.hist{write!(out," {count}")?;}
            writeln!(out)?;
            rank+=1;
        }
        store.push((g.len(),row));
    }
    for k in 1..=n{
        for r in 0..k{
            let (mut price,mut filled,mut least,mut most,mut ways,mut starts)=(INF,INF,INF,0,0,0);
            for (used,row) in &store{
                if *used>k{continue;}
                starts+=1;
                let cost=row.worst[k][r];
                if *used==k {filled=filled.min(cost);}
                if cost<price {price=cost;least=INF;most=0;ways=0;}
                if cost==price{ways+=1;least=least.min(*used);most=most.max(*used);}
            }
            writeln!(out,"0 {n} {k} {r} 0 {price} {filled} {least} {most} {ways} {starts}")?;
        }
    }
    Ok(())
}

// For eleven reports and six returns try every assignment of six different
// labels, with the remaining label used by all five nonreturning tests.
fn permutations(seq:&mut [usize;7],i:usize,all:&mut Vec<[usize;7]>){
    if i==7{all.push(*seq);return;}
    for j in i..7{
        seq.swap(i,j);permutations(seq,i+1,all);seq.swap(i,j);
    }
}
fn cases(g:&[usize;7],i:usize,left:usize,a:&mut [usize;7],rows:&mut Vec<[usize;7]>){
    if i==7{
        if left==0{rows.push(*a);}
        return;
    }
    for k in 0..=g[i].min(left){a[i]=k;cases(g,i+1,left-k,a,rows);}
}
fn eleven(parts:&[Vec<usize>],out:&mut impl Write)->io::Result<()>{
    let mut all=Vec::new();
    permutations(&mut [0,1,2,3,4,5,6],0,&mut all);
    for (rank,part)in parts.iter().filter(|x|x.len()<=7).enumerate(){
        let mut g=[0;7];g[..part.len()].copy_from_slice(part);
        let mut events=Vec::new();
        cases(&g,0,6,&mut [0;7],&mut events);
        for (case,a)in events.iter().enumerate(){
            let returning:Vec<_>=(0..7).flat_map(|j|std::iter::repeat_n(j,a[j])).collect();
            let mut price=INF;
            let mut leftover=0;
            for tags in &all{
                let u=tags[6];
                let mut changes=5-(g[u]-a[u]);
                for j in 0..6{changes+=usize::from(tags[j]!=returning[j]);}
                if changes<price{leftover=0;price=changes;}
                if changes==price{leftover|=1<<u;}
            }
            write!(out,"1 {rank} {case} 0 0")?;
            for v in g.iter().chain(a){write!(out," {v}")?;}
            writeln!(out," {price} {leftover}")?;
        }
    }
    Ok(())
}
fn reserve(old:&[usize;17],returned:u32)->u32 {
    // Directly choose eight labels, maximizing preservation and then
    // minimizing the numeric mask. Track the chosen labels in the DP.
    let mut best=[None;9];
    best[0]=Some((0usize,0u32));
    for label in 0..13{
        let members=old.iter().enumerate().filter(|x|*x.1==label)
            .fold(0u32,|total,(i,_)|total|(1<<i));
        let mut next=[None;9];
        for j in 0..=8{
            if let Some((score,bits))=best[j]{
                let keep=(score+(members&!returned).count_ones()as usize,bits);
                if next[j].is_none_or(|(s,b)|keep.0>s || (keep.0==s && keep.1<b)){next[j]=Some(keep);}
                if j<8{next[j+1]=Some((score+usize::from(members&returned!=0),bits|(1<<label)));}
            }
        }
        best=next;
    }
    best[8].unwrap().1
}

fn seventeen(out:&mut impl Write)->io::Result<()>{
    for design in 0..3{
        let pairs=4+design;
        let old:[usize;17]=std::array::from_fn(|i|if i<2*pairs{i/2}else{i-pairs});
        for mask in (0u32..1<<17).filter(|s|s.count_ones()==8){
            let mut labels=reserve(&old,mask);
            let taken=labels;
            let sink=(!taken).trailing_zeros()as usize;
            let mut fresh=[usize::MAX;17];
            let mut pending=mask;
            for label in 0..13{
                if labels&(1<<label)==0{continue;}
                if let Some(i)=(0..17).find(|&i|old[i]==label && mask&(1<<i)!=0){
                    fresh[i]=label;pending^=1<<i;labels^=1<<label;
                }
            }
            let mut changed=0;
            let mut packed=[0u64;2];
            let mut slip=[0usize;25];
            for i in 0..17{
                slip[i]=i;
                if pending&(1<<i)!=0{
                    let label=labels.trailing_zeros()as usize;
                    fresh[i]=label;labels^=1<<label;
                }else if mask&(1<<i)==0{
                    fresh[i]=if taken&(1<<old[i])==0{old[i]}else{sink};
                }
                assert!(fresh[i]<13);
                if fresh[i]!=old[i]{changed|=1u32<<i;}
                if i<8 {packed[0]|=(fresh[i]as u64)<<(4*i);}
                else {packed[1]|=(fresh[i]as u64)<<(4*(i-8));}
            }
            assert_eq!(labels,0);
            let mut pos=17;
            for i in 0..17{
                if mask&(1<<i)!=0{slip[pos]=i;pos+=1;}
            }
            // Reconstruct a comparison table from the active slips themselves.
            // Every repeated ordered pair of labels must force the same truth.
            let mut lookup=[[None;13];13];
            for i in 0..25{
                for j in 0..25{
                    if i==j{continue;}
                    let (a,b)=(fresh[slip[i]],fresh[slip[j]]);
                    let answer=slip[i]==slip[j];
                    if let Some(previous)=lookup[a][b]{assert_eq!(previous,answer);}
                    lookup[a][b]=Some(answer);
                }
            }
            writeln!(out,"2 {design} {mask} 0 0 {} {changed} {taken} {} {}",changed.count_ones(),packed[0],packed[1])?;
        }
    }
    Ok(())
}
fn main()->io::Result<()>{
    let mut out=io::BufWriter::new(io::stdout().lock());
    for n in 1..=17{
        let mut parts=Vec::new();
        partitions(n,n,n,&mut Vec::new(),&mut parts);
        parts.sort_by(|a,b|b.cmp(a));
        census(n,&parts,&mut out)?;
        if n==11{eleven(&parts,&mut out)?;}
    }
    seventeen(&mut out)?;
    out.flush()
}
