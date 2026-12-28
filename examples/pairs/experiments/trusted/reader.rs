// The Rust route works with the sets of possible newest names, one timer
// per offered ID and a numbered table for the listener.
use std::collections::{BTreeMap,BTreeSet};
use std::io::{self,Write};
const ALL:u32=(1<<20)-1;
fn switch(x:usize,y:usize)->u32{
    assert_ne!(x,y);
    1<<(4*x+y-usize::from(y>x))
}
fn merges(n:usize,out:&mut impl Write)->io::Result<()>{
    let mut pair=[[0u32;6];6];
    let mut limit=1;
    for i in 0..n{
        for j in i+1..n{pair[i][j]=limit;pair[j][i]=limit;limit*=2;}
    }
    let mut triple=[0u32;64];
    let mut serial=0;
    for i in 0..n{
        for j in i+1..n{
            for k in j+1..n{
                triple[(1<<i)|(1<<j)|(1<<k)]=1<<serial;
                serial+=1;
            }
        }
    }
    for u in 0..limit{
        let mut ends=[0u32;64];
        let mut base=1+n;
        for x in 0..n{
            for y in x+1..n{
                if pair[x][y]&u==0{base+=2;continue;}
                base+=1;
                for z in 0..n{
                    if z==x||z==y{continue;}
                    // xy and yx reach one state. Appending z puts all three
                    // names into its successor's required repeat answers.
                    ends[(1<<x)|(1<<y)|(1<<z)]|=1<<z;
                }
            }
        }
        let(mut need,mut all)=(0u32,0u32);
        for (j,&targets)in ends.iter().enumerate(){
            if targets!=0{base+=1;need|=triple[j];}
            if targets.count_ones()==3{all|=triple[j];}
        }
        // Either a fourth output table or a second copy of a triple.
        let cost=base+usize::from(all!=0 && n>=4);
        writeln!(out,"0 {n} {u} 0 0 {need} {all} {base} {cost}")?;
    }
    Ok(())
}
type Timers=[u8;5];
fn advance(a:Timers,x:usize,rank:bool)->Option<Timers>{
    if a[x]==0{return None;}
    let mut b=a;
    for i in 0..5{
        if x==i{b[i]=2;}
        else if a[i]<3&&(!rank||a[x]==3||a[i]>a[x]){b[i]=a[i].saturating_sub(1);}
    }
    Some(b)
}
fn run(word:&[usize],rank:bool)->(usize,u32){
    let mut state=[3;5];
    let mut answers=0;
    for (j,&x)in word.iter().enumerate(){
        if state[x]==3{answers|=1<<j;}
        if let Some(step)=advance(state,x,rank){state=step;}
        else{return(j+1,answers);}
    }
    (0,answers)
}
// The previous run must have length at least two and have the
// current name immediately before it. Otherwise no switch can matter.
fn triggers(word:&[usize])->(u32,usize){
    let(mut bits,mut first)=(0,0);
    for j in 3..word.len(){
        let y=word[j-1];
        if y==word[j]{continue;}
        let mut begin=j;
        while begin>0&&word[begin-1]==y{begin-=1;}
        if j-begin>=2&&begin>0&&word[begin-1]==word[j]{
            bits|=switch(word[j],y);
            if first==0{first=j+1;}
        }
    }
    (bits,first)
}
type Stat=BTreeMap<u32,usize>;
fn trials(out:&mut impl Write)->io::Result<[Stat;2]>{
    let mut groups=[Stat::new(),Stat::new()];
    for n in 0..=6{
        let mut word=vec![0;n];
        for code in 0..5usize.pow(n as u32){
            let mut k=code;
            for i in (0..n).rev(){word[i]=k%5;k/=5;}
            let (t,turns)=run(&word,false);
            let (d,names)=run(&word,true);
            let prefix=if d==0{n}else{d-1};
            let (bits,first)=triggers(&word[..prefix]);
            if d==0&&(n==4||n==6){
                *groups[(n-4)/2].entry(bits).or_default()+=1;
            }
            writeln!(out,"1 {n} {code} 0 0 {t} {d} {turns} {names} {bits} {first}")?;
        }
    }
    Ok(groups)
}

fn reply(state:usize,z:usize,mask:u32)->(bool,usize){
    if state==0{return (true,1+6*z);}
    let (x,y)=((state-1)%5,(state-1)/5);
    let first=x!=z&&y!=z;
    let keep=y==z&&x!=y&&mask&switch(x,y)==0;
    (first,if keep{state}else{1+5*z+y})
}

fn examine(mask:u32,rank:bool,out:&mut impl Write)->io::Result<()>{
    let mut seen=BTreeSet::new();
    let mut taken=BTreeSet::new();
    let mut stack=vec![([3u8;5],0usize)];
    let mut tally=[0usize;4];
    while let Some((a,s))=stack.pop(){
        if !seen.insert((a,s)){continue;}
        taken.insert(s);
        for z in 0..5{
            let Some(b)=advance(a,z,rank)else{tally[0]+=1;continue;};
            let (first,next)=reply(s,z,mask);
            if first!=(a[z]==3){tally[1]+=1;continue;}
            tally[2+usize::from(first)]+=1;
            stack.push((b,next));
        }
    }
    writeln!(out,"2 {mask} {} 0 0 {} {} {} {} {} {}",u8::from(rank),seen.len(),taken.len(),
      tally[0],tally[1],tally[2],tally[3])?;
    Ok(())
}
fn families(n:usize,stats:&Stat,out:&mut impl Write)->io::Result<()>{
    let cells:Vec<_>=stats.iter().map(|(a,b)|(*a,*b)).collect();
    let total:usize=stats.values().sum();
    let unit:usize=cells.iter().filter(|(m,_)|m&1!=0).map(|r|r.1).sum();
    let both=stats.get(&(switch(0,1)|switch(1,0))).copied().unwrap_or(0);
    let paired:Vec<_>=(0..5).flat_map(|x|(x+1..5).map(move |y|switch(x,y)|switch(y,x))).collect();
    let mut groups=BTreeMap::new();
    for mask in 0..=ALL{
        let mut failures=0;
        for &(needed,count)in &cells{
            if mask&needed!=0{failures+=count;}
        }
        let mut double=0;
        for &arcs in &paired{double+=usize::from(mask&arcs==arcs);}
        let key=(mask.count_ones(),double,failures);
        *groups.entry(key).or_insert(0usize)+=1;
    }
    for ((forgot,pairs,bad),howmany)in groups{
        writeln!(out,"3 {n} {forgot} {pairs} 0 {howmany} {total} {bad} {unit} {both}")?;
    }
    Ok(())
}
fn main()->io::Result<()>{
    let mut out=io::BufWriter::new(io::stdout().lock());
    for n in 0..=6{merges(n,&mut out)?;}
    let sets=trials(&mut out)?;
    let mut ascending=0;
    for i in 0..5{for j in i+1..5{ascending|=switch(i,j);}}
    let mut policies=vec![0,ALL,ascending,ALL^ascending];
    for j in 0..20{policies.extend([1<<j,ALL^(1<<j)]);}
    for p in policies{
        examine(p,false,&mut out)?;
        examine(p,true,&mut out)?;
    }
    families(4,&sets[0],&mut out)?;
    families(6,&sets[1],&mut out)?;
    out.flush()
}
