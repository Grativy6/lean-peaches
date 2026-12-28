// Reviewer B. Keep the largest number of groups per total, then evaluate
// arbitrary visible sheets by assigning whole groups to essential lines.
use std::io::{self,Write};
fn count(x:usize)->usize{x.count_ones() as usize}
fn private(n:usize,cuts:usize,w:&[usize],out:&mut impl Write)->io::Result<()>{
    let g=w.len();
    let mut cell=vec![0usize;n+1];
    cell[0]=1; // +1 means that zero itself has a representation
    for &x in w{
        for s in (x..=n).rev(){
            if cell[s-x]!=0{cell[s]=cell[s].max(cell[s-x]+1);}
        }
    }
    for (s,val) in cell.iter().enumerate(){writeln!(out,"1 {n} {g} {cuts} {s} {val}")?;}
    for h in 0..=g+1{
        let mut menu=1usize<<n;
        for (s,&r)in cell.iter().enumerate(){
            if r<2{continue;}
            let width=(r-1).min(h);
            menu|=((1usize<<width)-1)<<(n-s+1);
        }
        writeln!(out,"0 {n} {g} {cuts} {h} {menu}")?;
    }
    if n<=10{
        let mut freq=vec![vec![0usize;n+1];3];freq[0][n]=1;
        let mass:Vec<usize>=(0..(1<<g)).map(|x:usize|w.iter().enumerate()
            .filter(|(i,_)|x&(1<<i)!=0).map(|(_,v)|*v).sum()).collect();
        for (one,&a)in mass.iter().enumerate(){
            freq[1][n-a+usize::from(one!=0)]+=1;
            for other in 0..1<<g{
                // Two essential rows precisely when each offers a
                // group the other doesn't. A single row covers a nested pair.
                let union=one|other;
                let needed=usize::from(union!=0)+usize::from(union!=one&&union!=other);
                freq[2][n-mass[union]+needed]+=1;
            }
        }
        for (h,row)in freq.iter().enumerate(){
            write!(out,"2 {n} {g} {cuts} {h}")?;
            for y in row{write!(out," {y}")?;}
            writeln!(out)?;
        }
    }
    Ok(())
}
fn partitions(out:&mut impl Write)->io::Result<()>{
    // Cut a strip at every subset of its joins. Keep sorted lengths.
    for n in 1..=16{
        for cuts in (1<<(n-1))..(1<<n){
            let mut widths=vec![];let mut old=0;
            for j in 1..=n{
                if cuts&(1<<(j-1))!=0{widths.push(j-old);old=j;}
            }
            if widths.windows(2).all(|r|r[0]<=r[1]){private(n,cuts,&widths,out)?;}
        }
    }
    Ok(())
}

const INF:usize=100;
fn visible(n:usize,t:usize,vis:usize,groups:&[usize])->Vec<usize>{
    // Dynamic program on exactly which quotes remain after available
    // visible selections. Then project those survivors onto their groups.
    let all=(1<<n)-1;
    let mut cost=vec![INF;all+1];cost[all]=0;
    for j in 0..t{
        let reject=(vis>>(n*j))&all;
        for alive in 0..=all{
            let remain=alive&!reject;
            cost[remain]=cost[remain].min(cost[alive]+1);
        }
    }
    let mut price=vec![INF;1<<groups.len()];
    for (set,result)in price.iter_mut().enumerate(){
        let required=groups.iter().enumerate().filter(|(i,_)|set&(1<<i)!=0)
            .fold(0,|a,(_,b)|a|*b);
        for (alive,&p)in cost.iter().enumerate(){if alive&required==0{*result=(*result).min(p);}}
    }
    price
}
fn bill(price:&[usize],g:usize,q:usize)->usize{
    let mut menu=0usize;
    // Zero means use only public evidence. Other colors are rows 1..q.
    for mut c in 0..(q+1).pow(g as u32){
        let mut blocks=[0usize;4];
        for j in 0..g{blocks[c%(q+1)]|=1<<j;c/=q+1;}
        let r=price[blocks[0]];
        if r==INF||blocks[1..1+q].contains(&0){continue;}
        let works=(1..1<<q).all(|omitted:usize|{
            let mut due=blocks[0];
            for j in 0..q{if omitted>>j&1==1{due|=blocks[1+j];}}
            price[due]>=r+count(omitted)
        });
        if works{menu|=1<<(r+q);}
    }
    menu
}
fn arbitrary(n:usize,out:&mut impl Write)->io::Result<()>{
    for labels in 0..1<<(2*n){
        let mut groups=vec![];
        let mut legal=true;
        for i in 0..n{
            let x=(labels>>(2*i))&3;
            if x>groups.len(){legal=false;break;}
            if x==groups.len(){groups.push(0);}
            groups[x]|=1<<i;
        }
        if !legal{continue;}
        let g=groups.len();
        for t in 0..=if n<4{3}else{2}{
            for vis in 0..1<<(t*n){
                let price=visible(n,t,vis,&groups);
                let matched=usize::from(price[(1<<g)-1]==INF);
                let mut menu=0;
                for h in 0..=3{
                    if h<=g{menu|=bill(&price,g,h);}
                    writeln!(out,"3 {n} {} {labels} {h} {menu} {matched}",(t<<10)|vis)?;
                }
            }
        }
    }
    Ok(())
}
fn actual(out:&mut impl Write)->io::Result<()>{
    // Enumerate subviews of the full 10+h lines. Ties use the
    // lowest binary selection number with hidden line bits above 9.
    for side in 0..2{
        let end=if side==0{4}else{6};
        for h in 0..=3{for code in 0..1usize<<(3*h){
            let mut rows:Vec<usize>=(0..10).map(|i|1<<i).collect();
            for j in 0..h{
                let mut r=0;
                for i in 0..10{
                    let g=usize::from(i>=2)+usize::from(i>=end);
                    if code>>(3*j+g)&1==1{r|=1<<i;}
                }
                rows.push(r);
            }
            let mut masks=vec![0usize;1<<rows.len()];
            let(mut best,mut choice,mut ways)=(INF,0,0);
            for pick in 1..masks.len(){
                let prev=pick&(pick-1);
                masks[pick]=masks[prev]|rows[pick.trailing_zeros()as usize];
                if masks[pick]==1023{
                    let k=count(pick);
                    if k<best{best=k;choice=pick;ways=1;}
                    else if k==best{ways+=1;}
                }
            }
            writeln!(out,"4 {side} {h} {code} 0 {best} {} {} {ways}",choice>>10,choice&1023)?;
        }}
    }
    Ok(())
}

fn main()->io::Result<()>{
    let mut out=io::BufWriter::new(io::stdout().lock());
    partitions(&mut out)?;
    for n in 0..=4{arbitrary(n,&mut out)?;}
    actual(&mut out)?;
    out.flush()
}
