//! Four pressure links with one choice at each right endpoint. Standard library only.
//! There are ten possible turns, any link mask and one ignored turn name.
type Table = [u16; 1024];
const ALL:u16=1023;

fn positions()->Vec<(usize,usize)>{
    (0..4).flat_map(|a|(a+1..=4).map(move|b|(a,b))).collect()
}

fn rules()->(Table,Table){
    let edges=positions();
    let mut fixed=[0;1024];
    let mut retimed=[0;1024];
    for n in 0..1024{
        let g=n as u16;
        let mut cover=g;
        for (i,&(a,b)) in edges.iter().enumerate(){
            if edges.iter().enumerate().filter(|&(j,&(u,v))|
                g>>j&1==1 && a<=u && v<=b).count()>=2 {cover |=1<<i;}
        }
        fixed[n]=cover;
        let mut all=ALL;
        for skip in 0..11 {
            let mut paths=[[false;5];5];
            for (i,&(a,b)) in edges.iter().enumerate(){
                if i!=skip && (g>>i)&1==1 { paths[a][b]=true; }
            }
            for k in 0..5 {for i in 0..5 {for j in 0..5 {
                paths[i][j]|=paths[i][k]&&paths[k][j];
            }}}
            for (i,&(a,b)) in edges.iter().enumerate(){
                if i!=skip && !paths[a][b] { all &= !(1<<i); }
            }
        }
        retimed[n]=all;
    }
    (fixed,retimed)
}

fn schedules()->Vec<(usize,[u16;3])>{
    let edges=positions();
    let mut out=Vec::new();
    for mut x in 0..81 {
        let mut a=[0;3];
        let mut row=[0;4];
        for v in &mut row { *v=x%3; x/=3; }
        let cost=row.windows(2).filter(|w|w[0]!=w[1]).count();
        for (i,&(_,b)) in edges.iter().enumerate(){a[row[b-1]] |=1<<i;}
        out.push((cost,a));
    }
    out
}

fn pack(state:&[u16;3])->u64 {
    (u64::from(state[0])<<20)|(u64::from(state[1])<<10)|u64::from(state[2])
}

fn distribution(mut pairs:Vec<u64>)->(usize,u64,usize){
    pairs.sort_unstable();
    let (mut old,mut count,mut best,mut active,mut key)=(u64::MAX,0usize,0usize,0usize,0u64);
    for p in pairs {
        if p!=old {count+=1;active=0;old=p;}
        active+=1;
        if active>best {best=active;key=p;}
    }
    (count,key,best)
}

fn main(){
    let (fixed,retimed)=rules();
    let mut n=[0usize;4];
    let mut c=[0usize;4];
    let mut evidence=[Vec::with_capacity(4_000_000),Vec::with_capacity(4_000_000),
                      Vec::with_capacity(4_000_000)];
    let mut old=[0u16;3];
    let schedules=schedules();
    for mut index in 0..5_usize.pow(10){
        let mut src=[0u16;3];
        for i in 0..10 {
            match index%5 {
                0=>(),
                4=>{for s in &mut src{*s|=1<<i;}},
                m=>src[m-1]|=1<<i
            }
            index/=5;
        }
        if src.contains(&0){continue;}
        let rows=[src[1]|src[2],src[0]|src[2],src[0]|src[1]];
        let mut p=[[ALL;3];4];
        let mut q=[[ALL;3];4];
        // Intersect the possible submissions from every closed output.
        for &(cost,skip) in &schedules {
            let active=((rows[0]&skip[0])|(rows[1]&skip[1])|(rows[2]&skip[2])) as usize;
            for (i,&v) in skip.iter().enumerate(){
                p[cost][i]&=v|fixed[active];
                q[cost][i]&=v|retimed[active];
            }
        }
        for cost in 0..4{
            if cost!=0{
                for i in 0..3{
                    p[cost][i]&=p[cost-1][i];
                    q[cost][i]&=q[cost-1][i];
                }
            }
            if p[cost]==src {n[cost]+=1;}
            if q[cost]==src {
                c[cost]+=1;
                if cost>0 {
                    evidence[cost-1].push((pack(&q[0])<<30)|pack(&p[cost]));
                }
            }
        }
        assert_eq!(q[2],q[3]);
        if old==[0,0,0] && p[2]!=p[3] {old=src;}
    }
    println!("nominal {n:?}"); println!("all clocks {c:?}");
    println!("three-change distinction {old:?}");
    assert_eq!(n[0],76512); assert_eq!(c[0],6031000);
    assert!(n[2]<n[3] && c[1]<c[2] && c[2]==c[3]);
    for (i,groups) in evidence.into_iter().enumerate(){
        let (count,key,best)=distribution(groups);
        println!("switches {} saved both separately {count}, largest {best}, extra bits {}, key {key}",
                 i+1,usize::BITS-(best-1).leading_zeros());
    }
}
