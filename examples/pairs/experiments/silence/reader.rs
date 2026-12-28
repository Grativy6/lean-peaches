// Use the old reflected binary address to read a recipe. No subset
// generator is shared with the other reader. -1 means no available number.
use std::io::{self,Write};
type Row=[i32;3];
type Targets=Vec<usize>;

fn truth(e:usize,t:usize)->Row{
    let m=1usize<<e;
    let x=t.min(4*m+1-t);
    let n=(e+2)as i32;
    let read=|z:usize|{
        let p=z.count_ones()as i32;
        if t==x{p}else{n-p}
    };
    let a=if x==1{-1}else{
        read(match x%4{0=>x,1=>x-2,_=>x-1})
    };
    let b=if x==m{-1}else{read(x-usize::from(x>m))};
    [a,b,if x==2*m{-1}else{read(x)}]
}
fn code(row:Row,r:usize)->(usize,usize){
    let rad=r as i32;
    // Membership only changes at interval boundaries.
    let mut missing=0;
    let mut seen=0;
    for(i,x) in row.iter().enumerate(){
        if *x<0{missing|=1<<i;continue;}
        for y in [0.max(*x-rad),*x+rad+1]{
            let mut m=0;
            for(j,z)in row.iter().enumerate(){
                if *z>=0&&(*z-y).abs()<=rad{m|=1<<j;}
            }
            if m>0{seen|=1usize<<m;}
        }
    }
    (missing,seen)
}
fn sizes(e:usize,r:usize)->[usize;4]{
    let m=1usize<<e;
    if 2*r>=e{return [0,0,0,2];}
    let (f,a,c)=if r==0{
        (2+m/8*2,2*(m/4+(m/8).saturating_sub(1)),m/2)
    }else{(2,2*(m>>(2*r+2)).saturating_sub(1),0)};
    [f,a,c,f+a+c]
}
fn bill(e:usize,r:usize,l:usize,reuse:bool)->(i32,i32){
    let [f,_,c,h]=sizes(e,r);
    let k=l+1;
    if !reuse && k>h{return(-1,-1);}
    if 2*r>=e{return ((2*k)as i32,(k+1)as i32);}
    if reuse||k<=f{return(k as i32,k as i32);}
    let z=k-f;
    ((f+2*z-c.min(z/2))as i32,(k+1)as i32)
}
fn supply(e:usize,r:usize)->[Targets;4]{
    let m=1usize<<e;
    let mut f=vec![];let mut a=vec![];let mut b=vec![];let mut c=vec![];
    if 2*r<e{
        f.extend([2*m,2*m+1]);
        for t in 0..=4*m+1{
            let x=t.min(4*m+1-t);
            if x<=1||x==m||x==2*m{continue;}
            if r==0{
                if x<m{
                    if x%4==3||x%8==1{a.push(t);}
                }else{
                    match x%8{
                        1=>f.push(t),0|4|5=>b.push(t),3|7=>c.push(t),_=>()
                    }
                }
            }else if (x-1)%(1<<(2*r+3))==0{a.push(t);}
            else if x>m && x%(1<<(2*r+2))==0{b.push(t);}
        }
    }
    let [full,side,third,_]=sizes(e,r);
    assert_eq!((f.len(),a.len(),b.len(),c.len()),(full,side,side,third));
    [f,a,b,c]
}
fn queries(e:usize,r:usize,l:usize,fresh:bool,sets:&[Targets;4])->Targets{
    let m=1usize<<e;
    let k=l+1;
    let mut q=vec![];
    if bill(e,r,l,fresh).0<0{return q;}
    if e<=2*r{
        if fresh{q.extend(vec![1;k]);q.extend(vec![m;k]);}
        else{q.extend(&[1,4*m][..k]);q.extend(&[m,3*m+1][..k]);}
    }else if fresh{q.resize(k,2*m+1);}
    else{
        let [f,a,b,c]=sets;
        q.extend(f.iter().take(k));
        let z=k-q.len();
        let y=c.len().min(z/2);
        q.extend(&c[..y]);q.extend(&a[..z-y]);q.extend(&b[..z-y]);
    }
    assert_eq!(q.len(),bill(e,r,l,fresh).0 as usize);q
}
fn common(a:i32,c:i32,r:usize)->i32{
    if a<0||c<0||a.abs_diff(c)>2*r as u32{-1}else{0.max(a.max(c)-r as i32)}
}
fn catalog(e:usize,r:usize,out:&mut impl Write)->io::Result<()>{
    let n=4*(1usize<<e)+2;
    let (mut left,mut right)=(0,0);
    for t in 0..n{
        let row=truth(e,t);let [a,b,c]=row;let (free,num)=code(row,r);
        writeln!(out,"0 {e} {r} {t} 0 {a} {b} {c} {free} {num}")?;
        if e<=7&&r<=4{
            let val=common(a,c,r);
            if val<0{left+=usize::from(a>=0);right+=usize::from(c>=0);}
            writeln!(out,"4 {e} {r} {t} 0 {val} {left} {right}")?;
        }
    }
    let sets=supply(e,r);
    let [f,a,c,cap]=sizes(e,r);
    if e<=7&&r<=4{assert_eq!(left.max(right),cap);}
    for l in 0..=6.max(cap+1){
        if l>6&&l+1<cap{continue;}
        for again in 0..=1{
            let (x,y)=bill(e,r,l,again==1);
            let probes=queries(e,r,l,again==1,&sets);
            let moment:usize=probes.iter().enumerate().map(|(j,t)|(j+1)*(1+t)).sum();
            writeln!(out,"1 {e} {r} {l} {again} {f} {a} {c} {cap} {x} {y} {moment}")?;
            if e<=7&&r<=4&&l<=3{writeln!(out,"2 {e} {r} {l} {again} {x} {y}")?;}
        }
    }
    Ok(())
}
struct Scene{cas:usize,e:usize,r:usize,l:usize,live:usize}
impl Scene{
    fn remaining(&self,path:&[(usize,i32)])->Row{
        let mut cash=[self.l as i32;3];
        for &(t,reply)in path{
            let cols=truth(self.e,t);
            for (j,c)in cash.iter_mut().enumerate(){
                if *c<0{continue;}
                if reply<0{*c-=i32::from(cols[j]>=0);}
                else if cols[j]<0||cols[j].abs_diff(reply)>self.r as u32{*c=-1;}
            }
        }
        cash
    }
    fn visit(&self,q:&[usize],path:&mut Vec<(usize,i32)>,out:&mut impl Write)->io::Result<()>{
        let cash=self.remaining(path);
        let active:Targets=(0..3).filter(|&i|cash[i]>=0).collect();
        if active.is_empty(){return Ok(());}
        let code=path.iter().fold(0u64,|c,(_,y)|32*c+(y+1)as u64);
        let terminal=active.len()==1;
        let mut j=0;
        if self.live==1&&active.len()==2{
            j=q.iter().position(|&t|{
                let row=truth(self.e,t);
                common(row[active[0]],row[active[1]],self.r)<0
            }).unwrap();
        }
        let t=if terminal{-1}else{q[j]as i32};
        let [a,b,c]=cash;
        writeln!(out,"3 {} {} {} {code} {t} {a} {b} {c}",self.cas,self.live,path.len())?;
        if terminal{return Ok(());}
        let mut rest=q.to_vec();rest.remove(j);
        for y in -1..=(self.e+2+self.r)as i32{
            path.push((t as usize,y));self.visit(&rest,path,out)?;path.pop();
        }
        Ok(())
    }
}
fn main()->io::Result<()>{
    let mut out=io::BufWriter::new(io::stdout().lock());
    for e in 2..=11{for r in 0..=6{catalog(e,r,&mut out)?;}}
    for (cas,(e,r,l,reuse)) in [(3,2,1,false),(3,1,1,false),(3,1,2,true),(5,1,3,false),
        (3,0,6,false),(2,1,2,true)].into_iter().enumerate(){
        let q=queries(e,r,l,reuse,&supply(e,r));
        for live in 0..2{Scene{cas,e,r,l,live}.visit(&q,&mut vec![],&mut out)?;}
    }
    out.flush()
}
