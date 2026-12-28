// Read physical coordinates, independently of the earlier prediction table.
// The back end sees a list of support masks and per-channel requirements.
use std::collections::BTreeSet;
use std::io::{self,Write};
type Weights=[i32;4];
type Cuts=[i32;7];
const FULL:u32=(1<<21)-1;
const SIDES:[u8;7]=[1,2,4,8,3,5,9];
const EDGES:[(usize,usize);6]=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)];
fn direct(t:Cuts,w:Weights)->i32{
    let mut length=0;
    for (n,bits) in t.into_iter().zip(SIDES){
        let mut y=0;
        for (k,x) in w.into_iter().enumerate(){
            if bits&(1<<k)!=0 {y+=x;}
        }
        length+=n*y*y;
    }
    length
}
fn world(i:usize)->Cuts{
    let mut t=[1,1,20,1,1,2,1];
    if i<6{
        let (a,b)=EDGES[i];
        let both=(1<<a)|(1<<b);
        let side=SIDES.iter().position(|&x|x==both||x==15-both).unwrap();
        let delta=if i==0||i==5 {-1} else {1};
        t[a]+=delta;t[b]+=delta;t[side]-=delta;
    }
    assert!(t.iter().all(|x|*x>=0));
    t
}
fn rivals()->Vec<(i32,Cuts,Cuts)>{
    let mut results=Vec::new();
    for i in 0..7{
        for j in 0..7{
            if i==j {continue;}
            let (a,b)=(world(i),world(j));
            let q=direct(a,[1,2,-4,1]);
            if q==direct(b,[1,7,-3,-5]) {results.push((q,a,b));}
        }
    }
    results.sort();
    assert_eq!(results.iter().map(|r|r.0).collect::<Vec<_>>(),[349,353,357,373]);
    results
}
fn book()->BTreeSet<Weights>{
    let mut unit=vec![[0;4]];
    for (a,b) in EDGES{
        for s in [-1,1]{
            let mut w=[0;4];w[a]=s;w[b]=-s;unit.push(w);
        }
    }
    let mut result=BTreeSet::new();
    for x in &unit{
        for y in &unit{
            let z:Weights=std::array::from_fn(|k|x[k]+y[k]);
            if z.iter().any(|a|a%2!=0) && z.iter().find(|a|**a!=0).unwrap()>&0{
                result.insert(z);
            }
        }
    }
    result
}
fn update(counts:&mut[i32;4],pattern:u32,sign:i32){
    for (i,c) in counts.iter_mut().enumerate(){
        if pattern&(1<<i)!=0 {*c+=sign;}
    }
}
fn hist(roles:&[u32])->[[u32;22];22]{
    // Consecutive subsets differ in exactly one row.
    let mut counts=[0;4];
    let mut old=0u32;
    let mut freq=[[0;22];22];
    for i in 0..=FULL{
        let s=i^(i>>1);
        if i>0{
            let toggle=s^old;
            update(&mut counts,roles[toggle.trailing_zeros()as usize],if s&toggle==0{-1}else{1});
        }
        old=s;
        freq[*counts.iter().min().unwrap()as usize][s.count_ones()as usize]+=1;
    }
    freq
}

// Grow subsets in increasing ID order. Once a node is safe no strict
// superset can be minimal. Check deletions one by one at the first safe node.
fn grow(roles:&[u32],start:usize,s:u32,hits:[i32;4],output:&mut Vec<(u32,[i32;4])>){
    if hits.iter().all(|x|*x>=3){
        for i in 0..start{
            if s&(1<<i)!=0{
                let mut less=hits;
                update(&mut less,roles[i],-1);
                if less.iter().all(|x|*x>=3){return;}
            }
        }
        output.push((s,hits));
        return;
    }
    for i in start..roles.len(){
        let mut next=hits;
        update(&mut next,roles[i],1);
        grow(roles,i+1,s|(1<<i),next,output);
    }
}
fn states(roles:&[u32],out:&mut impl Write)->io::Result<Vec<u32>>{
    let mut sets=Vec::new();
    grow(roles,0,0,[0;4],&mut sets);
    sets.sort();
    let least=sets.iter().map(|x|x.0.count_ones()).min().unwrap();
    let winners:Vec<_>=sets.iter().map(|x|x.0).filter(|s|s.count_ones()==least).collect();
    // Any route has to add every missing member of the chosen winner.
    let distance:Vec<_>=sets.iter().map(|&(s,_)|
        winners.iter().map(|w|(w&!s).count_ones()).min().unwrap()).collect();
    for (i,&(s,h)) in sets.iter().enumerate(){
        let (mut total,mut shrinks,mut next)=(0,0,None);
        for (j,&(u,_)) in sets.iter().enumerate(){
            if (u&!s).count_ones()!=1 || u.count_ones()>s.count_ones(){continue;}
            total+=1;
            if u.count_ones()<s.count_ones(){shrinks+=1;}
            if distance[j]+1==distance[i]{
                let k=(u.count_ones(),u);
                if next.is_none_or(|old|k<old){next=Some(k);}
            }
        }
        // A legal step reducing that lower bound at every nonwinner
        // certifies attainability by induction without a shortest-path search.
        let dest=if distance[i]>0 {next.unwrap().1} else {s};
        writeln!(out,"1 {s} 0 0 0 {} {} {} {} {total} {shrinks} {} {dest}",h[0],h[1],h[2],h[3],distance[i])?;
    }
    Ok(sets.into_iter().map(|x|x.0).collect())
}
fn members(s:u32)->Vec<usize>{(0..21).filter(|i|s&(1<<i)!=0).collect()}
fn channels(roles:&[u32],k:usize)->Vec<u32>{
    (0..k).map(|q|roles.iter().enumerate().filter(|(_,r)|**r&(1<<q)!=0)
        .map(|(i,_)|1<<i).sum()).collect()
}
// Evaluate a claimed final list using only the final supporters and
// the relative order of omissions. No forward deletion simulation.
fn certificate(pools:&[u32],need:&[u32],order:&[usize],candidates:&[u32])->(u32,Vec<u32>,Vec<u32>){
    let mut result=None;
    for &v in candidates{
        if pools.iter().zip(need).any(|(p,d)|(v&p).count_ones()<*d){continue;}
        let mut now=vec![0;order.len()];
        let mut end=vec![0;order.len()];
        let mut later=0;
        for &i in order.iter().rev(){
            let item=1<<i;
            if v&item==0 {later|=item;continue;}
            for (j,p) in pools.iter().enumerate(){
                if p&item!=0 && (p&v).count_ones()==need[j] {
                    end[i]|=1<<j;
                    if p&later==0 {now[i]|=1<<j;}
                }
            }
        }
        if order.iter().all(|&i|v&(1<<i)==0||now[i]!=0) {
            assert!(result.replace((v,now,end)).is_none());
        }
    }
    result.unwrap()
}
fn quote_test(out:&mut impl Write)->io::Result<()> {
    let rows:Vec<Vec<i32>>=include_str!("origin/visible.tsv").lines().skip(1).map(|s|
        s.split('\t').skip(1).map(|v|v.parse().unwrap()).collect()).collect();
    let orders=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
    let suggestions:Vec<_>=(0..8).collect();
    for cap in 0..=3{
        let mut tests=vec![0u32;8];
        for card in 0usize..8{
            if card.count_ones()>cap {continue;}
            for i in 0..3{
                if rows.iter().enumerate().all(|(line,r)|card&(1<<line)==0 || r[0]==r[1+i]){
                    tests[card]|=1<<i;
                }
            }
        }
        for q in 1..=3{
            let need:Vec<_>=tests.iter().map(|t|t.count_ones().min(q)).collect();
            for (code,order) in orders.iter().enumerate(){
                let (v,t,e)=certificate(&tests,&need,order,&suggestions);
                writeln!(out,"4 {cap} {q} {code} 0 {v} {} {} {} {} {} {}",t[0],t[1],t[2],e[0],e[1],e[2])?;
            }
        }
    }
    Ok(())
}
fn main()->io::Result<()>{
    let mut out=io::BufWriter::new(io::stdout().lock());
    let rival=rivals();
    let mut roles=Vec::new();
    for (i,w) in book().into_iter().enumerate(){
        let mut mask=0;
        for (j,(_,a,b)) in rival.iter().enumerate(){
            if direct(*a,w)!=direct(*b,w){mask|=1<<j;}
        }
        roles.push(mask);
        writeln!(out,"0 {} 0 0 0 {} {} {} {} {mask}",i+1,w[0],w[1],w[2],w[3])?;
    }
    assert_eq!(roles.len(),21);
    let reduced=states(&roles,&mut out)?;
    for (d,f) in hist(&roles).into_iter().enumerate(){
        for (n,freq) in f.into_iter().enumerate(){
            if freq>0 {writeln!(out,"2 {d} {n} 0 0 {freq}")?;}
        }
    }
    let tests=channels(&roles,4);
    let mut orders=vec![members(FULL),members(FULL).into_iter().rev().collect()];
    for ids in [&[2,8,9,11][..],&[2,5,6,10,17,18],&[1,2,3,4,10,13,14,17,18]] {
        let mask=ids.iter().map(|v|1u32<<(v-1)).sum::<u32>();
        let mut order=members(FULL^mask);
        order.extend(members(mask));
        orders.push(order);
    }
    for (code,order) in orders.iter().enumerate(){
        let (v,t,e)=certificate(&tests,&[3;4],order,&reduced);
        for j in 0..21 {writeln!(out,"3 {code} {} 0 0 {v} {} {}",j+1,t[j],e[j])?;}
    }
    quote_test(&mut out)?;
    out.flush()
}
