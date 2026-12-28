//! Index count ledgers without expanding the catalog. Each vector includes the final zero.
use std::io::{self, BufRead};
use std::fmt::Display;

fn number(s: &str) -> Option<u128> {
    if s.is_empty() || s.len() > 39 || (s.len()>1 && s.starts_with('0')) ||
       !s.bytes().all(|x| x.is_ascii_digit()) { None } else { s.parse().ok() }
}

fn row(s: &str) -> Option<Vec<usize>> {
    let r: Vec<_> = s.split(',').map(|x|number(x).filter(|&z|z<=128).map(|z|z as usize))
        .collect::<Option<Vec<_>>>()?;
    if r.is_empty() || r.len()>128 || r.iter().sum::<usize>()>128 { None } else { Some(r) }
}

fn show<T: Display>(v: &[T]) -> String {
    v.iter().map(|x|x.to_string()).collect::<Vec<_>>().join(",")
}

// rows[i][prior][j] counts suffixes past i-1, with prior units already spent at i.
struct Catalog {
    caps: Vec<usize>,
    rows: Vec<Vec<Vec<u128>>>,
}

impl Catalog {
    fn new(caps: Vec<usize>) -> Self {
        let n=caps.len();
        let mut rows=vec![Vec::new();n+1];
        rows[n]=vec![vec![1u128]];
        for i in (0..n).rev() {
            let mut here=Vec::new();
            let next=caps.get(i+1).copied().unwrap_or(0);
            for prior in 0..=caps[i] {
                let mut poly=vec![0u128];
                for x in 0..=(caps[i]-prior).min(next) {
                    let child=&rows[i+1][x];
                    if poly.len()<child.len()+x { poly.resize(child.len()+x,0); }
                    for (j,&v) in child.iter().enumerate() {
                        poly[x+j]=poly[x+j].checked_add(v).expect("count exceeds u128");
                    }
                }
                here.push(poly);
            }
            rows[i]=here;
        }
        Self { caps, rows }
    }

    fn count(&self,i:usize,used:usize,left:Option<usize>) -> u128 {
        let d=&self.rows[i][used];
        match left {Some(k)=>d.get(k).copied().unwrap_or(0),None=>d.iter().sum()}
    }
    fn max(&self,i:usize,prior:usize,left:Option<usize>) -> usize {
        let next=self.caps.get(i+1).copied().unwrap_or(0);
        (self.caps[i]-prior).min(next).min(left.unwrap_or(usize::MAX))
    }

    fn get(&self, mut k:u128, mut left:Option<usize>) -> Option<Vec<usize>> {
        if k>=self.count(0,0,left) { return None; }
        let mut z=Vec::new();
        let mut prior=0;
        for i in 0..self.caps.len() {
            let mut choice=None;
            for x in 0..=self.max(i,prior,left) {
                let width=self.count(i+1,x,left.map(|n|n-x));
                if k<width { choice=Some(x); break; }
                k-=width;
            }
            prior=choice?;
            z.push(prior);
            left=left.map(|n|n-prior);
        }
        (k==0 && left.unwrap_or(0)==0).then_some(z)
    }

    fn rank(&self,z:&[usize],mut left:Option<usize>) -> Option<u128> {
        if z.len()!=self.caps.len() { return None; }
        let mut k=0;
        let mut prior=0;
        for (i,&x) in z.iter().enumerate() {
            if x>self.max(i,prior,left) { return None; }
            for t in 0..x { k+=self.count(i+1,t,left.map(|n|n-t)); }
            prior=x;
            left=left.map(|n|n-x);
        }
        (left.unwrap_or(0)==0).then_some(k)
    }
}

fn answer(line:&str)->Option<String> {
    if line.len()>2048 || !line.bytes().all(|b|(32..=126).contains(&b)) { return None; }
    let f:Vec<_>=line.split_whitespace().collect();
    if f.len()==2 && f[0]=="sizes" {
        let c=Catalog::new(row(f[1])?);
        return Some(format!("sizes {}",show(&c.rows[0][0])));
    }
    if f.len()!=4 {return None;}
    let j=if f[1]=="*" { None } else { Some(number(f[1]).filter(|&k|k<=128)? as usize) };
    let c=Catalog::new(row(f[3])?);
    let n=c.count(0,0,j);
    let bits=u128::BITS-n.saturating_sub(1).leading_zeros();
    let k=match f[0] {
        "get"=>number(f[2])?,
        "find"=>match c.rank(&row(f[2])?,j){
            Some(k)=>k,None=>return Some(format!("absent {n} {bits}"))
        },
        _=>return None,
    };
    if n==0 {return Some("empty".to_owned());}
    if k>=n {return Some(format!("outside {n} {bits}"));}
    let z=c.get(k,j).expect("page missing");
    assert_eq!(c.rank(&z,j),Some(k));
    Some(format!("page {n} {bits} {k} {}",show(&z)))
}

fn main() -> io::Result<()> {
    for line in io::stdin().lock().split(b'\n') {
        let line=line?;
        let trimmed=line.strip_suffix(b"\r").unwrap_or(&line);
        let s=std::str::from_utf8(trimmed).ok().and_then(answer);
        println!("{}",s.as_deref().unwrap_or("invalid"));
    }
    Ok(())
}
