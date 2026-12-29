use std::{io::{self,Read},collections::BTreeSet};
type N=i128;
const P:[N;11]=[2,3,5,7,11,13,17,19,23,29,31];
fn factors(a:N,b:N)->Vec<N>{
    let g=(1..=a.min(b)).rev().find(|&d|a%d==0&&b%d==0).unwrap();
    let mut sieve=[true;61];let mut flag=1;let mut before=0;let mut after=0;
    for p in 2..=60{
        if sieve[p]{
            for j in (2*p..=60).step_by(p){sieve[j]=false;}
            if a*b%p as N==0 {before+=flag;}
            if (a/g)*(b/g)%p as N==0 {after+=flag;}
            flag*=2;
        }
    }
    vec![a/g,b/g,before,after,before & !after]
}
fn fee(gap:N,offset:N)->N{
    let doubled=gap-2*offset.abs();
    assert!(doubled>0);
    let meets=|q:N| q*doubled*doubled>=4*232635_i128.pow(2)*1380649*300;
    let(mut l,mut r)=(0,1);
    while !meets(r){r*=2;}
    while r-l>1 {let m=(l+r)/2;if meets(m){r=m;}else{l=m;}}
    r
}
fn powers(n:usize,k:u32)->Vec<N>{
    let full=(1_i128<<n)-1;
    let mut candidates:Vec<N>=(1..=full).collect();
    let mut ans=vec![];
    for j in 1..=k+1{
        for p in P{
            let m=p.pow(j);
            let mut classes=std::collections::BTreeMap::new();
            for i in 0..n{
                let mut v=1;
                for (r,q)in P[..n].iter().enumerate(){
                    for _ in 0..k+u32::from(r!=i){v=v*q%m;}
                }
                *classes.entry(v).or_insert(0_i128)|=1<<i;
            }
            if classes.len()>1 {
                candidates.retain(|x|classes.values().all(|b|x&b!=*x));
            }
        }
        if j>=k {ans.push(candidates.len()as N);ans.extend(&candidates);}
    }
    ans
}
fn read(d:N)->(Vec<u8>,Vec<u8>){
    let (mut u,mut v)=(vec![],vec![]);
    for p in [7,11]{
        let mut t=vec![0u8;p as usize];
        for j in 0..p{t[(j*j%p)as usize]+=1;}
        let get=|x:N|t[(x*(x-d)*(x+d)).rem_euclid(p)as usize];
        for x in 0..p {u.push(get(x));v.push(get(x*d));}
    }(u,v)
}
fn width(max:N)->Vec<N>{
    let triples:Vec<_>=(1..=max).filter(|n|n%7!=0&&n%11!=0).map(read).collect();
    let mut all=BTreeSet::new();let mut most=0;
    for (first,_)in &triples{
        if !all.insert(first){continue;}
        let alternatives=triples.iter().filter(|(r,_)|r==first).map(|(_,b)|b).collect::<BTreeSet<_>>();
        most=most.max(alternatives.len());
    }
    let mut bits=0;while (1<<bits)<most{bits+=1;}
    vec![most as N,bits,all.len()as N]
}
fn profile(p:N,s:N,mask:N,sign:N)->N{
    let slots:Vec<u32>=(0..3).filter(|i|mask>>i&1!=0).collect();
    let mut cols=vec![];
    for kind in 0..2{
        for power in 0..slots.len(){
            let v:Vec<N>=slots.iter().map(|&j|{
                let scale=if j==2 {sign}else{1+p*(j+1)as N};
                let w=if kind==0{1}else{scale*p.pow((1-s)as u32)};
                w*(p*j as N).pow(power as u32)
            }).collect();
            cols.push(v);
        }
    }
    let mut total=0;
    for (r,i)in slots.into_iter().enumerate(){
        let mut a=cols.pop().unwrap();
        for b in &mut cols{
            while b[r]!=0{
                let ratio=a[r]/b[r];
                for j in 0..a.len(){a[j]-=ratio*b[j];}
                std::mem::swap(&mut a,b);
            }
        }
        let mut v=a[r].abs();assert_ne!(v,0);
        while v%p==0 {total+=p.pow(2-i);v/=p;}
    }
    total
}
fn main(){
    let id:N=std::env::args().nth(1).unwrap().parse().unwrap();
    let mut txt=String::new();io::stdin().read_to_string(&mut txt).unwrap();
    for row in txt.lines(){
        let t:Vec<N>=row.split_whitespace().map(|x|x.parse().unwrap()).collect();
        let n=t[0];
        let result=match id{
            42=>factors(n,t[1]),
            51=>{let a=fee(379121,n);let b=fee(3679799,n);vec![a,b,a+b,(a+b-625347518).max(0)]},
            65=>{
                let x=2630476743i128;let d=10_i128.pow((8-n)as u32);let e=t[1];let f=|v|(2*v+d)/(2*d);
                let (a,b,c,l)=(f(x-e),f(x+e),f(x+1-e),f(x+1+e));
                vec![a,b,c,l,(b-c+1).max(0)]
            },
            66=>powers(n as usize,t[1]as u32),
            74=>width(n),
            75=>vec![profile(n,t[1],t[2],1),profile(n,t[1],t[2],-1)],
            _=>panic!("unknown study")
        };
        println!("{}",result.iter().map(ToString::to_string).collect::<Vec<_>>().join(" "));
    }
}
