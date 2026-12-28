// Search from the two ends. A failed search must produce a genuine rival.
// The original prefix counts for the little sheets come from the input word.
use std::io::{self,Write};
type Row=(usize,usize,usize,usize);
fn id((x,y,l,u):Row)->usize{1+512*x+64*y+8*l+u}
fn small(s:&[usize],sheet:&[Row])->(usize,usize){
    let n=s.len()-1;
    let mut base=[0;5];
    for i in 0..n{let x=i+s[i+1]-s[i];base[2*i+1-x]|=1<<x;}
    let mut answer=[0usize;2];
    for mask in 0..1<<sheet.len(){
        let mut adj=base;
        for (l,&(i,j,a,b))in sheet.iter().enumerate(){
            if mask>>l&1==0{continue}
            let k=s[j]-s[i];
            if k==a{adj[j]|=1<<i;}
            if k==b{adj[i]|=1<<j;}
        }
        for (which,start)in [n,0].into_iter().enumerate(){
            let mut seen=0usize;
            let mut todo=1usize<<start;
            while todo!=0{
                let x=todo.trailing_zeros()as usize;
                seen|=1<<x;
                todo=(todo|adj[x])&!seen;
            }
            if seen>>(n-start)&1!=0{answer[which]|=1<<mask;}
            else{
                let h=|i:usize|s[i]+1-(seen>>i&1);
                assert_eq!(h(n)+1,s[n]+h(0)+2*which);
                for i in 0..n{assert!(h(i+1)>=h(i)&&h(i+1)<=h(i)+1);}
                for (l,&(i,j,a,b))in sheet.iter().enumerate(){
                    if mask>>l&1!=0{assert!((a..=b).contains(&(h(j)-h(i))));}
                }
            }
        }
    }
    (answer[0],answer[1])
}
fn enumerate(n:usize,out:&mut impl Write)->io::Result<()>{
    for w in 0usize..1<<n{
        let mut s=vec![0; n+1];
        for j in 0..n{s[j+1]=s[j]+(w>>j&1);}
        let mut menu=vec![];
        for j in 0..=n{for i in 0..=j{
            for b in 0..=j-i{for a in 0..=b{
                if (a..=b).contains(&(s[j]-s[i])){menu.push((i,j,a,b));}
            }}
        }}
        menu.sort_by_key(|&e|id(e));
        let mut emit=|r:&[Row]|->io::Result<()>{
            let mut ids=[0;3];for(j,&e)in r.iter().enumerate(){ids[j]=id(e);}
            let [x,y,z]=ids;let(a,b)=small(&s,r);
            writeln!(out,"0 {n} {w} {x} {y} {z} {a} {b}")
        };
        emit(&[])?;
        for (i,&a)in menu.iter().enumerate(){
            emit(&[a])?;
            for j in i..menu.len(){
                let b=menu[j];emit(&[a,b])?;
                for &c in &menu[j..]{emit(&[a,b,c])?;}
            }
        }
    }
    Ok(())
}

fn family(r:usize,exact:usize,out:&mut impl Write)->io::Result<()>{
    let scale=2+2*exact;
    let end=3*r-1;
    let n=scale*end;
    let s=|i:usize|(i+1)/2;
    let mut rows=vec![];
    for label in 0..=3*r{
        // Work out each link from its label only.
        let shared=label<=r;
        let (from,to)=if shared{(label,if label==r{end}else{label+1})}
            else if label<=2*r{
                (if label==r+1{0}else{label-1},if label==2*r{end}else{label})
            }else{
                (if label==2*r+1{end}else{label-2},if label==3*r{0}else{label-1})
            };
        let x=match (exact,shared,from){
            (1,false,f) if f==end=>n-1,
            (1,false,f)=>f*scale+1,
            _=>from*scale
        };
        let y=to*scale;
        let (i,j)=(x.min(y),x.max(y));
        let k=s(j)-s(i);
        let both=shared||exact==1;
        rows.push((i,j,if both||x>y{k}else{0},if both||x<y{k}else{j-i}));
    }
    let count=if r<=4{1<<rows.len()}else{8+rows.len()};
    let mut next=vec![Vec::new();n+1];
    let mut q=Vec::with_capacity(n+1);
    let mut closed=vec![false;n+1];
    for trial in 0usize..count{
        let block=|i:usize|if i<=r{1}else if i<=2*r{2}else{4};
        let use_it=|i:usize|if r<=4{trial>>i&1==1}else if trial<8{
            [0,1,2,4,3,5,6,7][trial]&block(i)!=0
        }else{block(i)==block(trial-8)&&i!=trial-8};
        let mut cost=0;
        for v in &mut next{v.clear();}
        for (x,&(i,j,a,b)) in rows.iter().enumerate(){
            if !use_it(x){continue}
            cost+=1;
            if s(j)-s(i)==b{next[i].push(j);}
            if s(j)-s(i)==a{next[j].push(i);}
        }
        let mut flags=[0;2];
        for (which,start)in [n,0].into_iter().enumerate(){
            q.clear();q.push(start);closed.fill(false);
            while let Some(i)=q.pop(){
                if closed[i]{continue}
                closed[i]=true;
                if i%2==0{
                    if i>0{q.push(i-1);}
                    if i<n{q.push(i+1);}
                }
                q.extend_from_slice(&next[i]);
            }
            if closed[n-start]{flags[which]=1;continue}
            let h=|i:usize|s(i)+usize::from(!closed[i]);
            assert_eq!(h(n)+1,s(n)+h(0)+2*which);
            for x in 0..n{assert!(h(x+1)>=h(x)&&h(x+1)<=h(x)+1);}
            for (label,&(i,j,l,u)) in rows.iter().enumerate(){
                if use_it(label){assert!((l..=u).contains(&(h(j)-h(i))));}
            }
        }
        let [a,b]=flags;
        writeln!(out,"1 {r} {exact} {trial} {n} {cost} {a} {b}")?;
    }
    Ok(())
}

fn main()->io::Result<()>{
    let mut out=io::BufWriter::new(io::stdout().lock());
    for r in [2,3,4,5,8,16,32,64,128,256,512]{for exact in 0..=1{family(r,exact,&mut out)?;}}
    for n in 0..=4{enumerate(n,&mut out)?;}
    out.flush()
}
