use std::io::{self, Read};
type N = i64;
fn starts(d:N,tail:&[N])->N{
    let all=(1_i64<<17)-1;
    let bright=(1<<1)|(1<<14)|(1<<16);
    let mut reachable=all;
    for symbol in tail.iter().rev().copied().chain(std::iter::repeat_n(1,(d+1)as usize)).chain([0,0]) {
        let sources=(0..=6).fold(0,|m,j|m|(reachable>>j));
        reachable=sources & if symbol==1 {bright} else {all^bright};
    }
    reachable&127
}
fn remains(m:N,d:N,design:N,cut:N,p:N)->bool {
    let l=[1,m,2*m][design as usize]; let r=4*m+1-l;
    if p==l || p==r{return false;}
    let rank=p-(p>l)as N-(p>r)as N;
    rank<cut||rank>=cut+d
}
fn fourth(m:N,d:N)->Vec<N>{
    let mut choices=Vec::new();
    if d<2*m{choices.push(4*m)}
    if d==m+1{choices.push(2*m+1)}
    choices.sort_unstable();
    for last in &choices{
        let mut masks=[0u32;3];
        for design in 0..3 {
            for cut in 0..=4*m-d{
                let value=[1,m,3*m+1,*last].iter().fold(0,|w,&j|2*w+remains(m,d,design,cut,j)as u32);
                masks[design as usize]|=1<<value;
            }
        }
        assert!((masks[0]&masks[1])|(masks[1]&masks[2])|(masks[0]&masks[2])==0);
    }
    choices.insert(0,choices.len()as N);choices
}
fn table()->[[u64;66];3]{
    let mut out=[[0u64;66];3];
    for (s,side)in out.iter_mut().enumerate(){
        for (j,cell)in side.iter_mut().enumerate(){
            for cut in 0..48{
                if remains(16,17,s as N,cut,j as N){*cell|=1u64<<cut;}
            }
        }
    }
    out
}
fn distance(tab:&[[u64;66];3],test:&[N])->Vec<N>{
    let mut total=0;let mut best=17;let mut after=17;
    let all=(1u64<<48)-1;
    for (a,b)in [(0,1),(0,2),(1,2)] {
        for i in 0..48{
            // Each bit of a lane is one of the 48 opposing cuts.
            let mut lanes=[0u64;5];
            let mut first=0;
            for (j,&x)in test.iter().enumerate(){
                let t=x as usize;
                let mut limb=tab[b][t]^if tab[a][t]>>i & 1==1 {all}else{0};
                if j==0{first=limb;}
                for plane in &mut lanes{
                    let carry=*plane & limb; *plane ^= limb;limb=carry;
                    if limb==0{break;}
                }
            }
            let mut active=all;let mut min=0;
            for p in (0..5).rev(){
                let better=active&!lanes[p];
                if better!=0{active=better;}else{min+=1<<p;}
            }
            if min<best{best=min;total=0}
            if min==best{total+=active.count_ones()as N}
            after=after.min(min-(active&first!=0)as N);
        }
    }
    vec![best,total,after]
}
fn score(m:N)->Vec<N>{
    let mut counts=[(4*m+2)/10;10];
    for k in 0..((4*m+2)%10){counts[k as usize]+=1;}
    let mut out=vec![];
    for a in [1,m,2*m]{
        let mut c=counts;c[(a%10)as usize]-=1;c[((4*m+1-a)%10)as usize]-=1;
        for (w,q) in [([0,1,0,2,0,2,0,0,0,0],3),([0,0,1,1,7,7,3,3,9,9],20)]{
            let base=(0..10).map(|i|w[i]*c[i]).sum::<N>()%q;
            if q==3{out.push(base);}
            let mut mask=1<<base;
            for i in 0..10{if c[i]>0{mask|=1<<((base+q-w[i])%q);}}
            out.push(mask);
        }
    }
    out
}
fn strip(a:N,b:N)->Vec<N>{
    let mut out=vec![];
    for k in 0..8{out.extend([16+49*k+a,33+49*k+b]);}
    out.push(408);
    let label=|z:N|{
        if z<16{return z+1;}
        let v=(z-16)%49;if v<34{v%17}else{v-33}
    };
    let mut start=0;
    for(i,z)in out.iter().enumerate(){
        let row=(start..=*z).fold(0,|mask,pos|mask|(1<<label(pos)));
        assert_eq!(row,(1<<17)-1);
        assert_eq!(label(*z),if i==16{0}else if i%2==0{a}else{b});
        start=*z;
    }
    assert!((out[15]..408).all(|v|label(v)!=0));
    // Reachable join positions. An interval has all symbols precisely when
    // its start is at most the earliest of the 17 last occurrences.
    let mut limit=vec![-1;409];let mut last=[-1;17];
    for z in 0..=408 {last[label(z)as usize]=z;limit[z as usize]=*last.iter().min().unwrap();}
    for order in [[a,b],[b,a]] {
        let mut possible=vec![0];let mut path=vec![];
        for t in 0..17 {
            let end:Vec<N>=(0..409).filter(|&z|{
                (t==16||label(z)==order[t%2])&&possible.iter().any(|&j|j<=limit[z as usize])
            }).collect();
            if end.is_empty(){path=vec![-1;17];break;}
            path.push(end[0]);possible=end;
        }
        out.extend(path);
    }
    out
}
fn main(){
    let id:N=std::env::args().nth(1).unwrap().parse().unwrap();
    let mut txt=String::new();io::stdin().read_to_string(&mut txt).unwrap();
    let tab=table();
    for row in txt.lines(){
        let c:Vec<N>=row.split_whitespace().map(|v|v.parse().unwrap()).collect();
        let v=match id{
            54=>vec![starts(c[0],&[0,0,1,0,1]),starts(c[0],&[0,1,1,1,1])],
            59=>{
                let mut last=0;let mut cost=17;
                for &x in &c{cost+=17+x-last+17*((last-x)>1)as N-17*((x-last)==16)as N;last=x;}
                vec![cost,(64-(cost-1).leading_zeros())as N]
            },
            60=>{
                let (mask,x,y,z)=(c[0],c[1],c[2],c[3]);
                let open=7^((1<<x)|(1<<y)|(1<<z));
                vec![open,(open!=0||(mask!=0&&mask!=1<<y))as N]
            },
            62=>fourth(c[0],c[1]),63=>distance(&tab,&c),
            67=>score(c[0]),68=>strip(c[0],c[1]),
            _=>panic!("unknown study")
        };
        println!("{}",v.iter().map(ToString::to_string).collect::<Vec<_>>().join(" "));
    }
}
