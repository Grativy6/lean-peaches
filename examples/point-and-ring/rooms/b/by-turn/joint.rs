//! Compare the four policies with three named, nonempty source logs.
//! Each turn has one of five behaviors under at most one local exclusion.
type Rules = [usize;1024];

fn tables() -> (Rules,Rules) {
    let edges:Vec<_>=(0..4).flat_map(|a|(a+1..=4).map(move|b|(a,b))).collect();
    let mut nominal=[0;1024];
    let mut clock=[0;1024];
    for g in 0..1024 {
        for (e,&(i,j)) in edges.iter().enumerate(){
            if g>>e&1!=0 && edges.iter().enumerate().filter(|&(k,&(a,b))|
                  i<=a && b<=j && g>>k&1!=0).count()<=2{
                nominal[g]|=1<<e;
            }
        }
        for d in 0..11 {
            let mut path=[[false;5];5];
            for (e,&(i,j)) in edges.iter().enumerate(){
                if e!=d && g>>e&1!=0 { path[i][j]=true; }
            }
            for k in 0..5 {for a in 0..5 {for b in 0..5 {
                path[a][b]|=path[a][k] && path[k][b];
            }}}
            for (e,&(i,j)) in edges.iter().enumerate(){
                if path[i][j] && !(i+1..j).any(|k|path[i][k]&&path[k][j]){
                    clock[g]|=1<<e;
                }
            }
        }
    }
    (nominal,clock)
}

fn close(rule:&Rules)->Rules{
    let mut all=[0;1024];
    for x in 0..1024 {all[rule[x]]|=x;}
    rule.map(|k|all[k])
}

fn summary(sorted:impl Iterator<Item=u64>,name:&str) -> usize{
    let (mut groups,mut best,mut best_key,mut prev,mut same)=(0usize,0u32,0u64,u64::MAX,0u32);
    for x in sorted{
        if x!=prev {groups+=1;same=0;prev=x;}
        same+=1;
        if best<same {best=same;best_key=x;}
    }
    println!("{name} profiles {groups} bits {} largest {best} extra {} key {best_key}",
      usize::BITS-(groups-1).leading_zeros(),u32::BITS-(best-1).leading_zeros());
    groups
}

fn main(){
    let (n,c)=tables();
    let a=close(&n);
    let b=close(&c);
    let mut pair=Vec::<u64>::with_capacity(5_usize.pow(10));
    let mut orig=Vec::<u32>::with_capacity(5_usize.pow(10));
    let mut local_from_global=Vec::<u32>::with_capacity(5_usize.pow(10)/2);
    let mut total=0;
    for mut x in 0..5_usize.pow(10){
        let mut p=0;
        let mut turn=[0;3];
        for e in 0..10 {
            match x%5 {
                4=>p|=1<<e,
                0=>(),
                k=>turn[k-1]|=1<<e,
            }
            x/=5;
        }
        if p==0 && turn.contains(&0){continue}
        total+=1;
        if b[p]!=p {continue}
        let views=[p|turn[1]|turn[2],p|turn[0]|turn[2],p|turn[0]|turn[1]];
        let project=|r:&Rules|->u32{
            ((r[views[0]]<<20)|(r[views[1]]<<10)|r[views[2]]) as u32
        };
        let old=project(&n);
        orig.push(old);
        if a[p]==p {local_from_global.push(old);}
        let mut local=0;
        for j in (0..10).rev() {
            local=local*5+if a[p]>>j&1!=0 {4} else if turn[0]>>j&1!=0 {1}
                else if turn[1]>>j&1!=0 {2} else if turn[2]>>j&1!=0 {3} else {0};
        }
        pair.push((u64::from(project(&c))<<24)|local);
    }
    println!("valid five-state profiles {total} simultaneous {}",pair.len());
    assert_eq!(pair.len(),9527089);
    assert_eq!(local_from_global.len(),4544277);
    local_from_global.sort_unstable();
    assert_eq!(summary(local_from_global.into_iter().map(u64::from),"nominal_global_to_local"),76512);
    orig.sort_unstable();
    assert_eq!(summary(orig.into_iter().map(u64::from),"nominal_global_to_both"),76512);
    pair.sort_unstable();
    summary(pair.iter().copied(),"separate_to_both");
    assert_eq!(summary(pair.iter().map(|x|x>>24),"clock_global_to_both"),6031000);
    for k in pair.iter_mut(){*k &= (1<<24)-1}
    pair.sort_unstable();
    assert_eq!(summary(pair.into_iter(),"nominal_local_to_both"),4544277);
}
