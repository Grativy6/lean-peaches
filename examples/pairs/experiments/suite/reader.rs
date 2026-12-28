// Generate paths from successive offsets. The state table uses the
// quotient/remainder numbering proved in the trusted-listener study.
use std::io::{self,Write};
type Word=Vec<usize>;
fn index(n:usize,x:usize,y:usize)->usize{
    assert_ne!(x,y);
    x*(n-1)+if y>x{y-1}else{y}
}
fn walks(n:usize)->Vec<Word>{
    let k=n/2;
    let mut result=Vec::new();
    let mut last=vec![2*k-1];
    for i in 0..k{
        let mut path=Vec::new();
        for j in 0..k{path.push(i+j);path.push((i+2*k-1-j)%(2*k));}
        if n%2==1{
            let start=path.remove(0);
            path.extend([2*k,start]);
            last.push(i);
        }
        result.push(path);
    }
    if n%2==1{result.push(last);}
    result
}
fn expand(path:&[usize])->Word{
    let mut out=vec![path[0]];
    for edge in path.windows(2){
        let(a,b)=(edge[0],edge[1]);
        out.extend([b,b,a,a,b]);
    }
    out
}
// Independent timer model for the promise. A new ID has timer three,
// closed zero. At rank two the next ID must be new or one of the two live.
fn inspect(n:usize,w:&[usize])->(usize,Vec<Option<(usize,usize)>>){
    let mut t=vec![3u8;n];
    let mut result=Vec::new();
    let mut repeat=false;
    for (j,&z) in w.iter().enumerate(){
        if t[z]==0{return(j+1,result);}
        let hit=if repeat && t[z]==1 {Some((z,t.iter().position(|i|*i==2).unwrap()))}else{None};
        result.push(hit);
        repeat=t[z]==2;
        let before=t[z];
        for a in &mut t{
            if *a<3&&(before==3||*a>before){*a=(*a).saturating_sub(1);}
        }
        t[z]=2;
    }
    (0,result)
}
fn advance(n:usize,q:usize,z:usize,f:impl Fn(usize,usize)->bool)->(bool,usize){
    if q==0{return (true,1+n*z+z);}
    let (x,y)=((q-1)%n,(q-1)/n);
    let keep=z==y && (x==y || !f(x,y));
    (z!=x && z!=y,if keep{q}else{1+n*z+y})
}
fn schedules(n:usize,out:&mut impl Write)->io::Result<()>{
    let mut seen=vec![None;n*(n-1)];
    for (s,path) in walks(n).iter().enumerate(){
        let w=expand(path);
        let (bad,read)=inspect(n,&w);
        assert_eq!(bad,0);
        let mut machines=[0;4];
        for (j,(&z,hit))in w.iter().zip(read).enumerate(){
            let (a,b)=if let Some((x,y))=hit{
                let i=index(n,x,y);
                assert!(seen[i].replace((s+1,j+1)).is_none());
                (x as i32,y as i32)
            }else{(-1,-1)};
            write!(out,"0 {n} {} {} 0 {z} {a} {b}",s+1,j+1)?;
            for (mode,state) in machines.iter_mut().enumerate(){
                let (reply,next)=advance(n,*state,z,|x,y| match mode{
                    0=>false,1=>true,2=>x<y,_=>(31*x+17*y+3)%7<3,
                });
                *state=next;
                write!(out," {}",u8::from(reply))?;
            }
            writeln!(out)?;
        }
    }
    for x in 0..n{
        for y in 0..n{
            if x==y{continue;}
            let(s,pos)=seen[index(n,x,y)].expect("undiscovered switch");
            writeln!(out,"1 {n} {x} {y} 0 {s} {pos}")?;
        }
    }
    Ok(())
}
fn all_tables(out:&mut impl Write)->io::Result<()>{
    let plan=walks(5);
    let mut t=Vec::new();
    for (s,path) in plan.iter().enumerate(){
        let word=expand(path);
        // A literal construction certificate. Probe number 4 and 6
        // in each overlapping six-offer block have opposite orientations.
        let mut slot=vec![None;word.len()];
        for (j,a)in path.windows(2).enumerate(){
            slot[5*j+3]=Some(index(5,a[0],a[1]));
            slot[5*j+5]=Some(index(5,a[1],a[0]));
        }
        for (j,&x)in word.iter().enumerate(){t.push((s+1,j+1,x,slot[j]));}
    }
    let mut totals=vec![0usize;t.len()];
    let mut histories=vec![0u32;t.len()];
    let mut transitions=[[(false,0usize,0usize,0u32);5];26];
    for q in 0..26{
        for x in 0..5{
            let mut idx=0;
            let(a,fixed)=advance(5,q,x,|_,_|false);
            let(_,forget)=if q==0{(true,fixed)}else{
                let(left,right)=((q-1)%5,(q-1)/5);
                if left!=right && x==right{idx=1<<index(5,left,right);}
                advance(5,q,x,|_,_|true)
            };
            transitions[q][x]=(a,fixed,forget,idx);
        }
    }
    for settings in 0..1u32<<20{
        let mut reconstructed=0u32;
        let mut state=0;
        for (j,&(_,pos,x,slot))in t.iter().enumerate(){
            if pos==1{state=0;}
            let(answer,fixed,forget,gate)=transitions[state][x];
            state=if settings&gate==0{fixed}else{forget};
            if let Some(z)=slot{reconstructed|=u32::from(answer)<<z;}
            totals[j]+=usize::from(answer);
            histories[j]|=1<<state;
        }
        assert_eq!(settings,reconstructed);
    }
    for (j,&(s,pos,_,slot))in t.iter().enumerate(){
        writeln!(out,"2 5 {s} {pos} 0 {} {} {}",slot.map_or(-1,|v|v as i32),
            totals[j],histories[j].count_ones())?;
    }
    Ok(())
}
// Predict the effect of each missing offer from its place in the blocks.
// At a join the next old name lies outside the distinct-ID window.
// Else the unique lost orientation depends on the run that was shortened.
fn deletions(n:usize,out:&mut impl Write)->io::Result<()>{
    for (s,p) in walks(n).iter().enumerate(){
        let word=expand(p);
        for (j,&lost) in word.iter().enumerate(){
            let (bad,x,y)=if j>0&&j+1<word.len()&&j%5==0{
                (j+3,-1,-1)
            }else{
                let base=j.min(word.len()-2)/5;
                let t=j-5*base;
                let (a,b)=(p[base]as i32,p[base+1]as i32);
                if t<=2{(0,a,b)}else{(0,b,a)}
            };
            writeln!(out,"3 {n} {} {} 0 {lost} {bad} {x} {y}",s+1,j+1)?;
        }
    }
    Ok(())
}
fn main()->io::Result<()>{
    let mut out=io::BufWriter::new(io::stdout().lock());
    for n in 2..=30{schedules(n,&mut out)?;}
    all_tables(&mut out)?;
    for n in 2..=30{deletions(n,&mut out)?;}
    out.flush()
}
