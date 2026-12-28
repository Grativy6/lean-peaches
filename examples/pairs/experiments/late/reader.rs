// Timer vectors rather than raw histories. Generate legal shapes, compare
// the finite-depth views, and verify every generated node is reachable.
use std::collections::{BTreeMap,BTreeSet};
use std::io::{self,Write};

fn digits(mut word:usize,n:usize,w:usize)->Vec<usize>{
    let mut xs=Vec::new();
    for _ in 0..n {xs.push(word%(w+2));word/=w+2;}
    xs
}
fn pack(v:&[usize],w:usize)->usize{
    v.iter().rev().fold(0,|z,x|z*(w+2)+x)
}
fn valid(v:&[usize],w:usize,rank:bool)->bool{
    if v.iter().all(|&x|x==w+1){return true;}
    if !v.contains(&w){return false;}
    for t in 1..=w {
        let copies=v.iter().filter(|&&x|x==t).count();
        if copies>1{return false;}
        if rank && copies==0 && v.iter().any(|&z|z<t){return false;}
    }
    true
}
fn next(v:&[usize],w:usize,rank:bool,i:usize)->i64{
    if v[i]==0{return -1;}
    let mut u=v.to_vec();
    for j in 0..v.len(){
        if i==j{u[j]=w;}
        else if v[j]!=w+1 && (!rank || v[i]==w+1 || v[j]>v[i]){
            u[j]=v[j].saturating_sub(1);
        }
    }
    pack(&u,w)as i64
}

fn view(v:&[usize],w:usize,rank:bool,d:usize)->usize{
    if d==0 || v.len()<2 || (rank&&v.len()<=w){return 0;}
    if !rank{return pack(&v.iter().map(|x|(*x).min(d)).collect::<Vec<_>>(),w);}
    let full = !v.contains(&(w+1));
    let visible=v.iter().any(|&x|x>0&&x<=w&&x<d);
    // With all names used, only the closed set can affect the future.
    // With no threatened position the same is true at this depth.
    if full || !visible {
        return v.iter().rev().fold(0,|code,x|2*code+usize::from(*x!=0));
    }
    64+v.iter().rev().fold(0,|code,x|
        (w+3)*code+if *x>w {w+2} else {(*x).min(d)})
}
fn witness(a:usize,b:usize,moves:&BTreeMap<usize,Vec<i64>>)->(usize,usize){
    for len in 1..=3{
        for word in 0..(1usize<<(2*len)){
            let(mut x,mut y)=(a,b);
            for shift in (0..len).rev(){
                let i=(word>>(2*shift))&3;
                let (nx,ny)=(moves[&x][i],moves[&y][i]);
                if (nx<0)!=(ny<0){return(len,word);}
                if nx<0{break;}
                x=nx as usize;y=ny as usize;
            }
        }
    }
    (0,0)
}

fn small(p:usize,n:usize,w:usize,out:&mut impl Write)->io::Result<()>{
    let rank=p==1;
    let mut moves=BTreeMap::new();
    let mut clocks=BTreeMap::new();
    for s in 0..(w+2).pow(n as u32){
        let v=digits(s,n,w);
        if !valid(&v,w,rank){continue;}
        moves.insert(s,(0..n).map(|i|next(&v,w,rank,i)).collect::<Vec<_>>());
        clocks.insert(s,v);
    }
    let mut live=BTreeSet::new();
    let mut queue=vec![pack(&vec![w+1;n],w)];
    while let Some(s)=queue.pop(){
        if live.insert(s){
            for &t in &moves[&s] {if t>=0 {queue.push(t as usize);}}
        }
    }
    assert_eq!(live.len(),moves.len());
    let mut classes=Vec::new();
    for d in 0..=w+2{
        let mut reps=BTreeMap::new();
        for (&s,v) in &clocks{
            reps.entry(view(v,w,rank,d)).or_insert(s);
        }
        writeln!(out,"0 {p} {n} {w} {d} {}",reps.len())?;
        classes.push(reps);
    }
    for (&s,v) in &clocks{
        write!(out,"1 {p} {n} {w} {s}")?;
        for t in &moves[&s] {write!(out," {t}")?;}
        for (d,r) in classes.iter().enumerate(){write!(out," {}",r[&view(v,w,rank,d)])?;}
        writeln!(out)?;
    }
    if n==4&&w==2{
        for &a in &live{
            for &b in live.range((a+1)..){
                let(len,word)=witness(a,b,&moves);
                writeln!(out,"2 {p} 4 {a} {b} {len} {word}")?;
            }
        }
    }
    Ok(())
}
fn choose(n:usize,k:usize)->u64{
    (1..=k.min(n-k)).fold(1,|v,i|v*(n+1-i)as u64/i as u64)
}
fn falling(n:usize,k:usize)->u64{
    (0..k).map(|i|(n-i)as u64).product()
}
fn wide(n:usize,w:usize,rank:bool,depth:usize)->u64{
    let d=depth.min(w+1);
    if d==0{return 1;}
    if !rank{
        // Allocate visible positions one ID at a time. Flag whether
        // a free nonclosed name remains for the undisclosed newest slot.
        let short=d<=w;
        let places=if short {d-1}else{w-1};
        let mut counts=vec![[0u64;2];places+1];
        counts[0][0]=1;
        for _ in 0..(if short {n}else{n-1}){
            let mut dest=vec![[0u64;2];places+1];
            for j in 0..=places{
                for bit in 0..=1{
                    dest[j][bit]+=counts[j][bit];
                    dest[j][1]+=counts[j][bit];
                    if j<places{dest[j+1][bit]+=counts[j][bit]*(places-j)as u64;}
                }
            }
            counts=dest;
        }
        if short {counts.iter().map(|a|a[1]).sum()}
        else {1+n as u64*counts.iter().map(|a|a[0]+a[1]).sum::<u64>()}
    }else{
        let mut count=0;
        // Sum over fixed closed sets first, then possible active lists.
        for closed in 0..=n-w{
            let ways=choose(n,closed);
            if d==1||closed==n-w{count+=ways;continue;}
            count+=ways*choose(n-closed,w)*falling(w,d-1);
            if closed==0{
                count+=1;
                for len in (w+2-d)..w{
                    count+=choose(n,len)*falling(len,len+d-1-w);
                }
            }
        }
        count
    }
}
fn main()->io::Result<()>{
    let mut out=io::BufWriter::new(io::stdout().lock());
    for model in [0,1]{
        for w in 1..=5{
            for n in 0..=6 {small(model,n,w,&mut out)?;}
            for d in 0..=w+2{
                writeln!(out,"3 {model} 17 {w} {d} {}",wide(17,w,model==1,d))?;
            }
        }
    }
    out.flush()
}
