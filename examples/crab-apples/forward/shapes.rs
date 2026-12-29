use std::{io::{self,Read},collections::{BTreeMap,BTreeSet}};
type Z=i128;
fn graph(p:&[Z],closed:bool)->Vec<(Vec<u16>,bool)>{
    let mut g=[0u16;7];
    let mut e=vec![(0,1),(0,2),(0,3),(1,2),(1,4),(2,3),(4,5),(4,6)];
    if closed {e.push((5,6))}
    for (u,v) in e{
        let (x,y)=(p[u]as usize,p[v]as usize);
        g[x]|=1<<y;g[y]|=1<<x;
    }
    let mut dist=[[8u16;7];7];
    let mind=g.iter().map(|m|m.count_ones()).min().unwrap();
    let mut points=0u16;
    for i in 0..7{
        dist[i][i]=0;
        if g[i].count_ones()==mind{points|=1<<i;}
        for j in 0..7{if g[i]>>j&1==1{dist[i][j]=1;}}
    }
    for k in 0..7{for u in 0..7{for v in 0..7{dist[u][v]=dist[u][v].min(dist[u][k]+dist[k][v]);}}}
    let near=(0..7).filter(|&k|g[k]&points!=0).fold(0u16,|v,k|v|(1<<k));
    (0..7).map(|i|{
        let mut r=dist[i].to_vec();
        r.extend((0..7).map(|k|if dist[i][k]<=2{g[k]}else{0}));
        (r,(g[i]&near).count_ones()==1)
    }).collect()
}
fn fraction(k:Z)->Z{
    const SCALE:Z=10_000_000_000_000_000_000_000;
    let (mut lo,mut hi)=(SCALE,SCALE);
    let (mut left,mut right)=(lo,hi);
    for j in 1..=37{
        let q=k*j;
        left=2*left/q;right=(2*right+q-1)/q;
        if j%2==1{lo-=right;if j<37{hi-=left;}}
        else{lo+=left;hi+=right;}
    }
    // Lower at odd 37, upper at even 36. Translate both outward bounds.
    let share=|exp|((6*k*k*k*SCALE-(6*k*k*k+12*k*k+12*k+8)*exp)*100000000)/(2*k*SCALE);
    assert!(lo>0&&lo<=hi&&share(hi)>0);
    assert_eq!(share(lo),share(hi));share(lo)
}
fn chord(j:Z)->Vec<Z>{
    let a=j*j+64;let b=16*j+64;
    let mut dist=BTreeMap::new();
    let vals=[(256,0,6),(4*a,4*b,6),(4*a+256,4*b,6),
          (2*a+128-16*j,2*b-128,24),(2*a+128+16*j,2*b+128,24)];
    for (u,v,k)in vals{*dist.entry((u,v)).or_insert(0)+=k;}
    let mut out=vec![dist.len()as Z];for((u,v),k)in dist{out.extend([u,v,k]);}
    // For t>0 the other candidate lengths have squares 4t² and
    // 2(1+t² ± t). All are at least 4 exactly when t >= phi.
    out.push((j>=0)as Z);out
}
fn corners()->[Z;12]{
    let mut destroyed=[0;12];let mut count=0;
    for (j,line)in include_str!("corners.txt").lines().enumerate(){
        let masks:Vec<Z>=line.split_whitespace().map(|v|v.parse().unwrap()).collect();
        assert!(masks.iter().all(|m|m&masks[0]==masks[0]));
        for (a,b) in destroyed.iter_mut().enumerate(){if masks[0]>>a&1==1{*b|=1<<j;}}
        count+=1;
    }
    assert_eq!(count,50);destroyed
}
fn design(m:Z)->Vec<Z>{
    let mut words=vec![];
    for (i,(a,b,c,d))in [(17,7,47,0),(16,6,47,1),(17,7,45,0)].iter().copied().enumerate(){
        let base=[a+b,a+c+d,a+d,b+c+d,b+d,c];
        for (j,col)in [[-2,4,-1,8,-2,4],[-7,3,5,21,35,-15]].iter().enumerate(){
            let mut word=base.to_vec();word.push(a+b+c+4*d);
            word.push(base.iter().zip(col).map(|(x,y)|x*y).sum());
            words.push((i,j,word));
        }
    }
    let mut out=vec![0;4];
    for i in 0..6 {for j in 0..i{
        let (x,f,u)=&words[i];let (y,g,v)=&words[j];
        let distance=u.iter().zip(v).filter(|(r,s)|r!=s).count()as Z;
        if distance+if f==g{0}else{m}<=2{
            out[0]+=(x!=y)as Z;out[1]+=(u!=v)as Z;out[2]+=(f!=g)as Z;out[3]+=1;
        }
    }}
    out
}
fn paint(p:usize,c:u8)->Vec<Z>{
    let v=include_str!("colors.txt").trim().as_bytes();assert_eq!(v.len(),545);
    let get=|x:usize|if p==x{c}else{v[x-1]-b'0'};
    let mut fail=0;
    for j in 1..=p/2{if get(j)==c&&get(p-j)==c{fail+=1;}}
    for j in 1..=545-p{if get(j)==c&&get(j+p)==c{fail+=1;}}
    let mut pairs=(1..=272).filter(|&j|v[j-1]!=v[545-j]).count()as Z;
    if p!=273{
        pairs-=(v[p-1]!=v[545-p])as Z;
        pairs+=(get(p)!=get(546-p))as Z;
    }
    vec![fail,pairs]
}
fn main(){
    let id:i32=std::env::args().nth(1).unwrap().parse().unwrap();
    let mut text=String::new();io::stdin().read_to_string(&mut text).unwrap();
    let destroyed=corners();
    for line in text.lines(){
        let v:Vec<Z>=line.split_whitespace().map(|x|x.parse().unwrap()).collect();
        let r=match id{
        32=>{
            let mut a=vec![0;4];let left=graph(&v,false);let right=graph(&v,true);
            for j in 0..7{
                let (ref u,w)=left[j];let (ref z,q)=right[j];
                for (p,t)in [u==z,w,q,u==z&&w!=q].iter().enumerate(){if *t{a[p]|=1<<j;}}
            }a
        },
        35=>vec![fraction(v[0])],
        36=>chord(v[0]),
        37=>{
            let dead=(0..12).filter(|j|v[0]>>j&1==1).fold(0,|m,j|m|destroyed[j]);
            let alive=((1<<50)-1)^dead;vec![alive,alive.count_ones()as Z]
        },
        38=>design(v[0]),
        39=>paint(v[0] as usize,v[1]as u8),
        58=>{
            let (a,c)=(v[0],v[1]);let mut out=vec![0,-a,-a,-a-c,-a-c,-2*a-c];
            let u=out.iter().collect::<BTreeSet<_>>().len();
            let b=out.iter().zip([true,true,false,false,true,false]).collect::<BTreeSet<_>>().len();
            out.extend([u as Z,b as Z]);out
        },
        _=>panic!("unknown study")
        };
        println!("{}",r.iter().map(ToString::to_string).collect::<Vec<_>>().join(" "));
    }
}
