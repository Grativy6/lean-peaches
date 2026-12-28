// Independent reader. Enumerate literal slips. When two numbered
// listeners disagree, the previous and current inputs locate the switch.
use std::io::{self,Write};
type Word=Vec<usize>;

fn quality(mut slip:usize,truth:usize)->u64{
    // Three base-ten digits. Nine means absent. Otherwise a digit is
    // a pair of trits, with trit two an unreadable answer.
    let mut lost=0;
    let mut prices=[(0usize,0usize);3];
    for (i,p) in prices.iter_mut().enumerate(){
        let mut digit=slip%10;slip/=10;
        if digit==9 {lost+=1;continue;}
        for j in 0..2{
            match digit%3{
                2=>p.1+=1,
                z=>p.0+=usize::from(z!=((truth>>(2*i+j))&1))
            }
            digit/=3;
        }
    }
    let mut mask=0u64;
    for exempt in 0..=3{
        let (mut wrong,mut blank)=(0,0);
        for (j,(t,e)) in prices.iter().enumerate(){
            if exempt!=j {wrong+=*t;blank+=*e;}
        }
        for u in usize::from(exempt<3)..=1{
            for w in lost..=1{
                for t in wrong..=2{for e in blank..=2{
                    mask|=1u64<<((2*u+w)*9+3*t+e);
                }}
            }
        }
    }
    mask
}
fn certify(row:&[usize],s:usize)->(usize,usize){
    let mut best=(0,0);
    for h in 1..=*row.iter().max().unwrap(){
        let score=row.iter().map(|&x|x.min(h)).sum::<usize>().saturating_sub(s*h);
        if score>best.0 {best=(score,h);}
    }
    best
}
fn reports(out:&mut impl Write)->io::Result<()>{
    let base:Vec<_>=(0..1000).map(|c|quality(c,0)).collect();
    for alt in 0usize..64{
        let mut common=[0;36];
        for (slip,&left)in base.iter().enumerate(){
            if left==0{continue;}
            let mut overlap=left&quality(slip,alt);
            while overlap!=0{
                common[overlap.trailing_zeros()as usize]+=1;
                overlap&=overlap-1;
            }
        }
        let row:Word=(0..3).map(|i|((alt>>(2*i))&3).count_ones()as usize).collect();
        for (q,&count)in common.iter().enumerate(){
            let (s,t,e)=(q/9,q/3%3,q%3);
            let available=base.iter().filter(|&&m|m&(1<<q)!=0).count();
            let d=certify(&row,s).0;
            assert_eq!(d<=2*t+e,count!=0);
            writeln!(out,"0 {alt} {s} {t} {e} {available} {count} {d}")?;
        }
    }
    for code in 0usize..7usize.pow(6){
        let mut v=code;
        let a:Word=(0..6).map(|_|{let x=v%7;v/=7;x}).collect();
        if a.windows(2).any(|p|p[0]>p[1]){continue;}
        for s in 0..6{
            let (v,h)=certify(&a,s);
            writeln!(out,"1 {code} {s} 0 0 {} {v} {h}",a.iter().sum::<usize>())?;
        }
    }
    Ok(())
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

fn pair(n:usize)->Vec<Word>{
    let mut result=vec![];
    for start in 0..n{
        let mut row=vec![start];
        for j in 1..n{
            let x=row[j-1];
            row.push((x+if j%2==1{n-j}else{j})%n);
        }
        result.push(row);
    }
    result
}
fn uniform(n:usize,p:usize)->Vec<Word>{
    let mut seq=vec![];
    for _ in 0..p/2{seq.extend(pair(n));}
    if p%2==1{seq.extend(walks(n));}
    seq
}
fn fill(n:usize,s:usize,q:usize)->Vec<Word>{
    if q==n{return uniform(n,s+3);}
    let mut seq=uniform(n,s+1);
    let half=seq.last().unwrap().len()!=n;
    let mut next=pair(n);
    if half{
        let last=seq.last_mut().unwrap();
        for z in 0..n{if !last.contains(&z){last.push(z);}}
        let mut rename=vec![0;n];
        for (j,z) in next.remove(0).into_iter().enumerate(){rename[z]=last[(n/2+j)%n];}
        for w in &mut next{for x in w{*x=rename[*x];}}
    }
    seq.extend(next.into_iter().take(q));
    seq
}
fn key(n:usize,x:usize,y:usize)->usize{x.max(y)*n+x.min(y)}
fn measure(n:usize,s:usize,d:usize,paths:Vec<Word>,carry:bool,out:&mut impl Write)
    ->io::Result<(usize,usize,usize)>{
    let m=paths.len();
    let mut visits=vec![0usize;n*n];
    let mut remaining=vec![0usize;n*n];
    for w in &paths{
        let mut seen=vec![false;n];
        for &x in w{assert!(!seen[x]);seen[x]=true;}
        for edge in w.windows(2){visits[key(n,edge[0],edge[1])]+=1;}
    }
    for (i,&p) in visits.iter().enumerate(){
        if p>0{
            let cap=(1..=d).find(|&v|(p-s)*v>=d).unwrap();
            remaining[i]=d+s*cap;
        }
    }
    let mut counts=vec![vec![0;m];n*n];
    let (mut offers,mut moment)=(0,0);
    for (j,path)in paths.iter().enumerate(){
        let row=j+1;
        let mut w=vec![path[0]];
        for edge in path.windows(2){
            let(x,y)=(edge[0],edge[1]);
            let i=key(n,x,y);
            let r=remaining[i].div_ceil(visits[i]);
            assert!(r>0);
            visits[i]-=1;remaining[i]-=r;
            w.push(y);
            for _ in 0..r{w.extend([y,x,x,y]);}
        }
        offers+=w.len();
        let(illegal,expected)=inspect(n,&w);
        assert_eq!(illegal,0);
        let(mut a,mut b)=(0,0);
        for (t,&z)in w.iter().enumerate(){
            let pos=t+1;
            let(p,x)=advance(n,a,z,|_,_|false);
            let(q,y)=advance(n,b,z,|_,_|true);
            a=x;b=y;
            let hit=if p!=q{
                assert_eq!(expected[t],Some((z,w[t-1])));
                let idx=n*z+w[t-1];counts[idx][j]+=1;idx as i32
            }else{assert_eq!(expected[t],None);-1};
            if carry{writeln!(out,"4 {n} {m} {row} {pos} {z} {hit} {}",w.len())?;}
            moment+=row*pos*(z+1);
        }
    }
    let least=(0..n*n).filter(|i|i/n!=i%n).map(|i|certify(&counts[i],s).0).min().unwrap();
    assert!(least>=d);
    Ok((offers,moment,least))
}
fn main()->io::Result<()>{
    let mut out=io::BufWriter::new(io::stdout().lock());
    reports(&mut out)?;
    for n in 2..=19{for s in 0..=4{
        for d in 1..=9{for h in 1..=d{
            let p=s+h;
            let plan=uniform(n,p);
            let (cost,moment,left)=measure(n,s,d,plan,false,&mut out)?;
            writeln!(out,"2 {n} {s} {d} {p} {cost} {moment} {left}")?;
        }}
        if s!=0{for q in 0..=n{
            let plan=fill(n,s,q);
            let m=plan.len();
            let (cost,moment,left)=measure(n,s,3,plan,n==17&&s==1,&mut out)?;
            writeln!(out,"3 {n} {s} 3 {m} {cost} {moment} {left}")?;
        }}
    }}
    out.flush()
}
