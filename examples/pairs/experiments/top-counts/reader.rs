use std::collections::{BTreeSet,BTreeMap};
use std::io::{self,Write};

type Vector=Vec<u64>;
struct Page{a:Vec<usize>,hist:Vector}
fn census(n:usize)->Vec<Page>{
    // Start with the one-part decomposition. Decrement the last part
    // larger than one, then make the new suffix as large as possible.
    let mut out=vec![];
    let mut desc=vec![n];
    loop{
        let a:Vec<usize>=desc.iter().rev().copied().collect();
        let mut cells=vec![0u64;n+1];cells[0]=1;
        for &part in &desc{
            for j in (part..=n).rev(){cells[j]+=cells[j-part];}
        }
        let mut hist=cells[1..].to_vec();
        hist[0]+=1; // a completely quiet hidden line also costs n
        assert_eq!(hist.iter().sum::<u64>(),1u64<<a.len());
        out.push(Page{a,hist});
        let mut rest=1;
        while desc.last()==Some(&1){desc.pop();rest+=1;}
        if let Some(x)=desc.last_mut(){
            *x-=1;let size=*x;
            while rest>=size{rest-=size;desc.push(size);}
            if rest>0{desc.push(rest);}
        }else{break;}
    }
    out
}
fn tag(a:&[usize])->u64{
    let mut mask=0;
    for &x in a.iter().rev(){mask=(mask<<x)|(1u64<<(x-1));}
    mask
}
fn cutoff(n:usize,gap:usize,r:usize)->usize{
    if r==0{return n.saturating_sub(gap)/2;}
    let spare=n-(r+gap*r*(r-1)/2);
    if r<2||spare<2{0}else{gap*(r-2)+spare/2}
}

// To agree at a disputed slot, each side with a positive reading
// there must spend its own zeroing allowance.
fn minima(h:&[&Vector])->[(i32,u64,u64);2]{
    let mut clauses=BTreeSet::new();
    let mut pool=0u64;
    for (i,&a)in h.iter().enumerate(){for b in &h[..i]{
        let(mut x,mut y)=(0,0);
        for (j,(&u,&v))in a.iter().zip(b.iter()).enumerate(){
            if u!=v{
                if u>0{x|=1u64<<j;}
                if v>0{y|=1u64<<j;}
            }
        }
        assert_ne!(x|y,0);
        pool|=x|y;
        clauses.insert(((x|y).count_ones(),x.min(y),x.max(y)));
    }}
    let mut best=[(100,0,0);2];
    let mut read=pool;
    loop{
        let size=read.count_ones()as i32;
        if size<=best[1].0{
            let mut ok=2;
            for &(_,x,y) in &clauses{
                let a=x&read;let b=y&read;
                if a|b==0{ok=0;break;}
                if a.count_ones()<2&&b.count_ones()<2{
                    ok=1;
                    if size>best[0].0{break;}
                }
            }
            for item in &mut best[..ok]{
                if size<item.0{*item=(size,1,read);}
                else if size==item.0{item.1+=1;item.2=item.2.min(read);}
            }
        }
        if read==0{break;}
        read=(read-1)&pool;
    }
    for entry in &mut best{if entry.0==100{*entry=(-1,0,0);}}
    best
}
fn pages(n:usize,out:&mut impl Write)->io::Result<()>{
    let all=census(n);
    for p in &all{
        write!(out,"0 {n} {} {} 0",p.a.len(),tag(&p.a))?;
        for z in &p.hist{write!(out," {z}")?;}
        writeln!(out)?;
    }
    for gap in 0..=3{
        let mut by_size=BTreeMap::<usize,Vec<&Vector>>::new();
        for p in &all{
            if p.a.windows(2).all(|w|w[0]+gap<=w[1]){
                for k in [0,p.a.len()]{by_size.entry(k).or_default().push(&p.hist);}
            }
        }
        for (&r,set)in &by_size{
            let d=cutoff(n,gap,r);
            let view=|len:usize|set.iter().map(|row|&row[..len]).collect::<BTreeSet<_>>().len();
            assert_eq!(view(d),set.len());
            let short=view(d.saturating_sub(1));
            if d!=0{assert!(short<set.len());}
            writeln!(out,"1 {n} {gap} {r} 0 {} {d} {short}",set.len())?;
            if r==0&&n<=10{
                for mask in 0u64..1u64<<n{
                    let(mut good,mut safe)=(true,true);
                    for i in 1..=d{
                        let x=mask>>(i-1)&1;let y=mask>>(n-i-1)&1;
                        good&=(x|y)!=0;
                        safe&=2*i<n&&x&y!=0;
                    }
                    writeln!(out,"2 {n} {gap} {mask} 0 {} {}",good as u8,safe as u8)?;
                }
            }
            if (n<=10&&r>0)||(n==17&&gap<=1&&r==5){
                for (damage,&(s,t,k))in minima(set).iter().enumerate(){
                    writeln!(out,"3 {n} {gap} {r} {damage} {s} {t} {k}")?;
                }
            }
        }
    }
    if n==33{
        let named:Vec<_>=all.iter().filter(|r|matches!(&r.a[..],
          [2,3,4,8,16]|[1,2,4,9,17]|[1,2,4,8,18])).map(|p|&p.hist).collect();
        assert_eq!(named.len(),3);
        for(damage,&(s,t,k))in minima(&named).iter().enumerate(){
            writeln!(out,"4 33 1 5 {damage} {s} {t} {k}")?;
        }
    }
    Ok(())
}
fn main()->io::Result<()>{
    let mut out=io::BufWriter::new(io::stdout().lock());
    for n in 1..=33{pages(n,&mut out)?;}
    out.flush()
}
