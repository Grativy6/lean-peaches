//! Four pressure links. Rust standard library only. See rosters.md.
use std::collections::HashMap;
type Mask = usize;
const N:usize = 1024;
const ALL:usize = N-1;
type Rules = [Mask;N];

fn edges() -> Vec<(usize,usize)> {
    (0..4).flat_map(|i|(i+1..=4).map(move |j|(i,j))).collect()
}

fn tables() -> (Rules,Rules) {
    let pairs=edges();
    let mut old=[0;N];
    let mut core=[0;N];
    // Cover relation of the transitive closure after each possible deletion.
    for input in 0..N {
        for (index,&(i,j)) in pairs.iter().enumerate() {
            if input>>index&1==0 {continue}
            let mut inside=0;
            for (k,&(x,y)) in pairs.iter().enumerate() {
                if i<=x && y<=j && input>>k&1==1 {inside+=1}
            }
            if inside<=2 {old[input]|=1<<index}
        }
        for skip in 0..11 {
            let mut path=[[false;5];5];
            for (k,&(i,j)) in pairs.iter().enumerate() {
                if k!=skip && input>>k&1==1 {path[i][j]=true}
            }
            for k in 0..5 { for i in 0..5 {for j in 0..5 {
                path[i][j]|=path[i][k] && path[k][j];
            }}}
            for (k,&(i,j)) in pairs.iter().enumerate() {
                if path[i][j] && !(i+1..j).any(|t|path[i][t]&&path[t][j]) {
                    core[input]|=1<<k;
                }
            }
        }
        assert_eq!(old[input],old[core[input]]);
    }
    (old,core)
}

fn largest(rule:&Rules) -> Rules {
    let mut group=[0;N];
    for (log,&x) in rule.iter().enumerate() {group[x]|=log}
    let max=rule.map(|x|group[x]);
    for i in 0..N { assert_eq!(rule[max[i]],rule[i]); }
    max
}

#[derive(Default)]
struct Counts { with_shared:[u128;11], only_singles:[u128;11], checked:usize }

impl Counts {
    fn price(&self, m:usize) -> u128 {
        assert!(m>=2);
        let mut n=0;
        let mut falling=1;
        for h in 0..=m.min(10) {
            if h>0 {falling*= (m+1-h) as u128}
            n+=self.with_shared[h]*falling;
            if h==m {n+=self.only_singles[h]*falling}
        }
        n
    }
}

// Restricted-growth strings: new exclusive names appear in first-use order.
fn visit(bit:Mask, h:usize, union:Mask, common:Mask, owners:&mut [Mask;10],
         max:&Rules, out:&mut Counts) {
    if bit==N {
        out.checked+=1;
        let (mut one,mut two)=(0,0);
        for &group in &owners[..h] {
            let forbidden=ALL ^ max[union^group];
            if group&forbidden!=group {return}
            two |= one&forbidden;
            one |= forbidden;
        }
        // Every absent turn must be disallowed by at least two views.
        // Those already impossible in the full pool are impossible in all.
        if (max[union]&!union)&!two!=0 {return}
        if common!=0 {out.with_shared[h]+=1}
        else {out.only_singles[h]+=1}
        return
    }
    visit(bit<<1,h,union,common,owners,max,out);
    visit(bit<<1,h,union|bit,common|bit,owners,max,out);
    for i in 0..=h {
        owners[i]|=bit;
        visit(bit<<1,h+usize::from(i==h),union|bit,common,owners,max,out);
        owners[i]^=bit;
    }
}

fn count(rule:&Rules,scenario:&str) -> Counts {
    let mut out=Counts::default();
    visit(1,0,0,0,&mut [0;10],&largest(rule),&mut out);
    println!("{} checked {} codes with first-use naming",scenario,out.checked);
    println!("shared {:?}",out.with_shared);
    println!("no shared {:?}",out.only_singles);
    for m in [2,3,4,5,6,7,8,9,10,11,17,137] {
        let k=out.price(m);
        println!("{} {} names {} profiles {} bits",scenario,m,k,(k-1).ilog2()+1);
    }
    out
}

// Independent three-name count. A turn can be absent, supplied by one
// specific person, or survive every single departure. No orbit reduction.
fn raw(old:&Rules, changed:&Rules, expected:u128) {
    let mut codes=Vec::<u32>::with_capacity(5_usize.pow(10));
    for mut num in 0..5_usize.pow(10) {
        let (mut a,mut b,mut c)=(0,0,0);
        for i in 0..10 {
            match num%5 {
                1 => a|=1<<i,2 => b|=1<<i,3 => c|=1<<i,
                4 => {a|=1<<i;b|=1<<i;c|=1<<i},
                _ => ()
            }
            num/=5;
        }
        if a*b*c!=0 {
            codes.push((changed[b|c]<<20 | changed[a|c]<<10 | changed[a|b]) as u32);
        }
    }
    codes.sort_unstable();
    codes.dedup();
    assert_eq!(codes.len() as u128,expected);
    let mut groups=HashMap::new();
    for &x in &codes {
        let n=x as usize;
        let prev=(old[n>>20],old[n>>10&ALL],old[n&ALL]);
        *groups.entry(prev).or_insert(0usize)+=1;
    }
    let (key,&v)=groups.iter().max_by_key(|(k,v)|(**v,**k)).unwrap();
    println!("direct {} profiles in {} old groups, largest {:?} {} extra bits {}",
             codes.len(),groups.len(),key,v,(v-1).ilog2()+1);
    assert_eq!(groups.len(),76512);
}

fn main(){
    let (old,changed)=tables();
    let before=count(&old,"nominal");
    for (m,x) in [(2,24336),(3,76512),(4,194136),(17,45780170),(137,631349334530)] {
        assert_eq!(before.price(m),x)
    }
    let after=count(&changed,"clock");
    assert_eq!(after.price(2),883*883);
    raw(&old,&changed,after.price(3));
}
