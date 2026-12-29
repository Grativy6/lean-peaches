use std::io::{self,Read};
type N=i64;
fn choose(n:N,k:N)->N{
    if k<0||k>n{return 0}
    (1..=k).fold(1,|c,t|c*(n-t+1)/t)
}
fn primitive(n:N)->N{
    (1<<(n-1))-(1..n).filter(|j|n%j==0).map(primitive).sum::<N>()
}
fn is_prime(n:N)->bool{n>=2 && !(2..n).any(|k|n%k==0)}
fn music()->Vec<N>{
    let mut p=[true;1145];p[0]=false;p[1]=false;
    for i in 2..p.len(){if p[i]{for j in (2*i..p.len()).step_by(i){p[j]=false;}}}
    let mut k=0;
    (0..p.len()).map(|i|{k+=p[i]as usize;p[i] as N+2*(p[k] as N)}).collect()
}
fn overlap(n:N,cap:N)->Vec<N>{
    let mut v=vec![0,1];
    for f in 1..=n {
        let left=(f..=n).map(|r|choose(r-1,f-1)).filter(|c|c%2==1).map(|c|if cap==1{c}else{1}).sum::<N>();
        v.push((left+1)/2);
    }
    v[0]=v.iter().sum();v
}
fn answer(id:N,c:&[N],p:&[N])->Vec<N>{
    let n=c[0];
    match id{
        40=>{
            let shown=(c[1]-(n-20)).clamp(0,2);
            vec![match shown{0=>choose(20,2),1=>choose(13,1),_=>1}]
        },
        41=>vec![(1<<(n-1))-primitive(n)-1,(n>18&&is_prime(n))as N],
        43=>{
            let mut ans=vec![0];
            for w in 1..=40 {
                let mut notes=0;let mut count=0;let mut same=true;
                for j in n..n+2*w{
                    if j<n+w{notes+=p[j as usize]&1;count+=p[j as usize]>>1;}
                    same&=p[j as usize]==p[(j+w)as usize];
                }
                if same&&(1..=5).contains(&notes)&&count>0{ans.push(w);}
            }
            ans[0]=(ans.len()-1)as N;ans
        },
        44=>vec![if n>=40&&(n-40)%64==0{3*((n-40)/64)+2}else{-1},
                 if n>=40&&(n-40)%128==0{3*((n-40)/128)+1}else{-1}],
        45=>{
            let h=(n+2..).find(|j|is_prime(*j)).unwrap();
            vec![h,(1<<(h-1))+1]
        },
        46=>{
            let mut a=vec![0];
            for m in 2..n {if n%m==0{a[0]+=1;a.extend([m,n/m])}}
            a
        },
        47=>{
            let d=if n<0{262145}else{1<<n};
            let lo=(35999156*d+999999999)/1000000000;
            let hi=35999198*d/1000000000;
            let mut a=vec![(hi-lo+1).max(0)];
            a.extend(lo..=hi);a
        },
        48=>{
            let mut v=vec![3];
            for r in 1..=n{for j in 1..=r{v.push(3*choose(r-1,j-1))}}
            v.push(3<<n);v
        },
        49=>overlap(n,c[1]),
        50=>vec![if n==0{0}else{(18..).find(|j|is_prime(*j)).unwrap()},128-2*n,n],
        52=>(n-c.iter().min().unwrap()..=n).collect(),
        _=>panic!("unknown study")
    }
}
fn main(){
    let id=std::env::args().nth(1).unwrap().parse().unwrap();
    let mut input=String::new();io::stdin().read_to_string(&mut input).unwrap();
    let p=music();
    for line in input.lines(){
        let c:Vec<N>=line.split_whitespace().map(|x|x.parse().unwrap()).collect();
        println!("{}",answer(id,&c,&p).iter().map(ToString::to_string).collect::<Vec<_>>().join(" "));
    }
}
