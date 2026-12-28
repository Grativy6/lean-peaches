// Count boundary crossings on tight directed graphs, never enumerate rival words.
// Cover a smallest uncovered boundary by one of its labels. Pack by inclusion or exclusion.
use std::io::{self,Write};

#[derive(Clone,Copy)]
struct Line{a:usize,b:usize,forward:bool,back:bool}
fn line(a:usize,b:usize,mode:u8)->Line{Line{a,b,forward:mode!=2,back:mode!=3}}
fn boundaries(n:usize,w:usize,rows:&[Line])->Vec<(bool,u32)>{
    let mut cuts=vec![];
    for s in 1..1usize<<(n+1){
        let inside=|x:usize|s>>x&1!=0;
        if inside(0)==inside(n){continue}
        let exits=|i:usize,j:usize|inside(i)&&!inside(j);
        if (0..n).any(|i|if w>>i&1!=0{exits(i,i+1)}else{exits(i+1,i)}){continue}
        let mut cost=0;
        for (i,x)in rows.iter().enumerate(){
            if (x.forward&&exits(x.a,x.b))||(x.back&&exits(x.b,x.a)){cost|=1<<i;}
        }
        cuts.push((inside(0),cost));
    }
    cuts
}

// Keep only the inclusion-minimal failure sets. Each has at most 15 labels.
fn add(out:&mut Vec<u32>,mask:u32){
    if out.iter().any(|x|mask&x==*x){return}
    out.retain(|x|mask&x!=mask);
    out.push(mask);
}
fn cover(sets:&[u32])->u16{
    if sets.is_empty(){return 0}
    let mut m=*sets.iter().min_by_key(|x|x.count_ones()).unwrap();
    if m==0{return 15}
    let mut price=15;
    while m!=0{
        let bit=m&m.wrapping_neg();m^=bit;
        let left:Vec<u32>=sets.iter().copied().filter(|x|x&bit==0).collect();
        price=price.min(1+cover(&left));
        if price==1{break}
    }
    price
}
fn pack(sets:&[u32],used:u32)->u16{
    if let Some((&x,tail))=sets.split_first(){
        if x==0{return 15}
        let no=pack(tail,used);
        if x&used!=0{return no}
        no.max(1+pack(tail,used|x))
    }else{0}
}
fn result(cuts:&[(bool,u32)],mask:u32)->u16{
    let(mut lo,mut hi)=(Vec::new(),Vec::new());
    for &(up,edge)in cuts{add(if up{&mut hi}else{&mut lo},edge&mask);}
    let l=cover(&lo);let h=cover(&hi);
    assert_eq!((l,h),(pack(&lo,0),pack(&hi,0)));
    let(j,p)=if l==15||h==15{(15u16,15u16)}else{
        for m in hi{add(&mut lo,m);}
        (cover(&lo),pack(&lo,0))
    };
    assert!(j<16&&p<16);
    l|h<<4|j<<8|p<<12
}

fn grid(kind:usize,n:usize,w:usize,groups:Vec<Vec<Line>>,out:&mut impl Write)->io::Result<()>{
    let mut rows=vec![];
    let mut sizes=vec![];
    let mut trials=1usize;
    for g in groups{
        sizes.push((g.len()+1,rows.len()));
        trials*=g.len()+1;rows.extend(g);
    }
    let cuts=boundaries(n,w,&rows);
    for base in (0..trials).step_by(8){
        let count=8.min(trials-base);
        let mut digits=0u128;
        for j in 0..count{
            let mut id=base+j;
            let mut chosen=0u32;
            for &(radix,first)in &sizes{
                let digit=id%radix;id/=radix;
                if digit!=0{chosen|=1<<(first+digit-1);}
            }
            digits|=(result(&cuts,chosen)as u128)<<(16*j);
        }
        writeln!(out,"{kind} {n} {w} {base} {count} {digits}")?;
    }
    Ok(())
}
fn main()->io::Result<()>{
    let mut out=io::BufWriter::new(io::stdout().lock());
    for (kind,last)in [(0,5),(1,3)]{
        for n in 1..=last{for w in 0..1<<n{
            let mut groups=vec![];
            for i in 0..n{
                let mut count=0;
                for j in i+1..=n{
                    count+=w>>(j-1)&1;
                    let mut g=vec![line(i,j,1)];
                    if kind==1&&count>0&&count<j-i{g.push(line(i,j,2));g.push(line(i,j,3));}
                    groups.push(g);
                }
            }
            grid(kind,n,w,groups,&mut out)?;
        }}
    }
    for (kind,n,w,arcs)in [
        (2,3,5,vec![(0,2,1),(1,3,1),(0,3,2),(1,2,1)]),
        (3,4,6,vec![(0,1,1),(0,3,1),(1,3,1),(2,4,1)]),
        (4,6,21,vec![(0,1,1),(1,4,1),(0,4,1),(2,3,1),(3,6,1),(2,6,1)])
    ]{
        let groups=arcs.into_iter().map(|(i,j,mode)|vec![line(i,j,mode)]).collect();
        grid(kind,n,w,groups,&mut out)?;
    }
    out.flush()
}
