//! Minimum post office layouts and reusable manuals. Natural chains are written in site order.
//! Number canonical (nondecreasing) lists from zero, in lexicographic order.
use std::io::{self, BufRead};
use std::collections::VecDeque;
use std::fmt::Display;

const MAX_K:usize=90;
const LIMIT:usize=2*MAX_K+1;

fn number(s:&str)->Option<u128> {
    if s.is_empty() || s.len()>39 || s.len()>1 && s.starts_with('0') ||
       !s.bytes().all(|c|c.is_ascii_digit()) {return None;}
    s.parse().ok()
}
fn csv<T:Display>(v:&[T])->String {v.iter().map(|x|x.to_string()).collect::<Vec<_>>().join(",")}
fn parse(s:&str,n:usize)->Option<Vec<usize>> {
    let seq:Vec<_>=s.split(',').map(|x|number(x)
        .filter(|&a|a>=2 && a<=n as u128).map(|a|a as usize)).collect::<Option<_>>()?;
    if seq.iter().sum::<usize>()==n {Some(seq)}else{None}
}

struct Catalog{
    // slots[m][d][q] counts chains of sum m, all lengths >=d, at least q odd.
    slots:Vec<Vec<[u128;4]>>,
    lines:Vec<[u128;4]>,
}
impl Catalog {
    fn new() -> Self {
        let mut slots=vec![vec![[0u128;4];LIMIT+2];LIMIT+1];
        let mut lines=vec![[0u128;4];LIMIT+1];
        for w in &mut slots[0]{w[0]=1;}
        lines[0][0]=1;
        for m in 1..=LIMIT {
            for d in (1..=m).rev(){
                for q in 0usize..4{
                    let left=q.saturating_sub(d%2);
                    slots[m][d][q]=slots[m][d+1][q]+slots[m-d][d][left];
                    if d>=2 {lines[m][q]+=lines[m-d][left];}
                }
            }
        }
        Self{slots,lines}
    }
    fn count(&self,n:usize)->u128 { self.slots[n][2][3] }
    fn index(&self,n:usize,seq:&[usize])->Option<u128>{
        let mut v=seq.to_vec();v.sort_unstable();
        let (mut m,mut least,mut need)=(n,2,3usize);
        let mut rank=0;
        for d in v{
            for a in least..d{rank+=self.slots[m-a][a][need.saturating_sub(a%2)];}
            least=d; m-=d; need=need.saturating_sub(d%2);
        }
        (m==0 && need==0).then_some(rank)
    }
    fn get(&self,n:usize,mut i:u128)->Option<Vec<usize>>{
        if i>=self.count(n){return None;}
        let (mut m,mut d,mut q)=(n,2,3usize);
        let mut out=Vec::new();
        while m>0{
            if d>m{return None;}
            let r=q.saturating_sub(d%2);
            let span=self.slots[m-d][d][r];
            if i<span{out.push(d);m-=d;q=r;}
            else{i-=span;d+=1;}
        }
        (i==0 && q==0).then_some(out)
    }
    fn profile(&self,n:usize)->String{
        let c=self.count(n);
        let bits=u128::BITS-c.saturating_sub(1).leading_zeros();
        format!("counts {} {c} {bits}",self.lines[n][3])
    }
    fn answer(&self,line:&str)->Option<String>{
        if line.len()>2048 || !line.bytes().all(|b|(32..=126).contains(&b)) {return None;}
        let f:Vec<_>=line.split_whitespace().collect();
        if f.len()<2{return None;}
        let k=number(f[1]).filter(|&x|x>=4 && x<=MAX_K as u128)? as usize;
        let n=k*2+1;
        match (f[0],f.len()){
            ("count",2)=>Some(self.profile(n)),
            ("table",2) if k<=10=>{
                let mut rows=Vec::new();
                for m in 0..=n{
                    let v:Vec<_>=(1..=n+1).map(|d|self.slots[m][d][0]).collect();
                    rows.push(csv(&v));
                }
                Some(rows.join(";"))
            },
            ("manual",3)=>{
                let i=number(f[2])?;
                Some(match self.get(n,i){
                    Some(v)=>{assert_eq!(self.index(n,&v),Some(i));format!("manual {i} {}",csv(&v))},
                    None=>"outside".to_owned()
                })
            },
            ("site",3)=>{
                let v=parse(f[2],n)?;
                Some(match self.index(n,&v){
                    Some(i)=>format!("manual {i} {}",csv(&self.get(n,i)?)),
                    None=>"one-odd".to_owned()
                })
            },
            ("compare",4)=>{
                let v=parse(f[2],n)?;
                let w=parse(f[3],n)?;
                let (Some(x),Some(y))=(self.index(n,&v),self.index(n,&w)) else {
                    return Some("one-odd".to_owned());
                };
                if x==y {
                    let mut starts=vec![VecDeque::new();n+1];
                    let mut p=1;
                    for &a in &w{starts[a].push_back(p);p+=a;}
                    let mut address=Vec::new();
                    for &a in &v{
                        let pos=starts[a].pop_front()?;
                        address.extend(pos..pos+a);
                    }
                    Some(format!("same {x} {}",csv(&address)))
                }else{
                    for d in 2..=n{
                        let a=v.iter().filter(|&&u|u==d).count();
                        let b=w.iter().filter(|&&u|u==d).count();
                        if a!=b{return Some(format!("different {x} {y} {d} {a} {b}"));}
                    }
                    None
                }
            },
            _=>None
        }
    }
}

fn main()->io::Result<()>{
    let cat=Catalog::new();
    for line in io::stdin().lock().split(b'\n'){
        let s=line?;
        let raw=s.strip_suffix(b"\r").unwrap_or(&s);
        let ans=std::str::from_utf8(raw).ok().and_then(|x|cat.answer(x));
        println!("{}",ans.as_deref().unwrap_or("invalid"));
    }
    Ok(())
}
