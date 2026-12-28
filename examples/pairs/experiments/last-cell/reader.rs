// Independent address loop using the original VM and its own observer.
use std::collections::BTreeSet;
mod host {
    #![allow(dead_code)]
    include!("origin/wisp.rs");
    pub fn read(w:u32)->(u64,u32){
        let (mut trace,mut failed)=(0u64,0u32);
        for i in 0..4 {
            let (x,y)=(i>=2,i%2==1);
            let mut q=12*i;
            let c=observe(w,x,y,|_,cells|{
                trace|=u64::from(cells)<<q;
                q+=3;
            }).unwrap();
            assert_eq!(q,12*(i+1));
            assert_eq!(c,(trace>>(q-1))&1==1);
            if c!=(x^y){failed|=1<<i}
        }
        (trace,failed)
    }
}
const COUNT:usize=18*18*18*18;
const ALL:u64=(1<<48)-1;
#[derive(Clone,Copy)]
struct Edge{mask:u64,count:usize,first:usize}
// Maintain the minimal requirements as each rival arrives.
// Once a set has a strict subset it never needs reconsideration.
fn add(set:&mut Vec<Edge>,row:Edge){
    for old in set.iter_mut(){
        if old.mask & row.mask == old.mask{
            if old.mask==row.mask{old.count+=row.count;old.first=old.first.min(row.first)}
            return
        }
    }
    set.retain(|e|e.mask & row.mask !=row.mask);
    set.push(row);
}
// Different route from the Python first-unhit-row recursion.
// Split on the busiest remaining cell. Use any disjoint obligations as a lower bound.
fn walk(edges:&[u64],taken:u64,available:u64,best:&mut u32,plans:&mut BTreeSet<u64>){
    let n=taken.count_ones();
    if edges.is_empty(){
        if n<*best{*best=n;plans.clear()}
        if n==*best{plans.insert(taken);}
        return
    }
    if n>=*best{return}
    let mut weight=[0u32;48];
    let(mut reserved,mut lower)=(0,n);
    let mut forced=0;
    for &e in edges{
        let mut m=e&available;
        if m==0{return}
        if m.is_power_of_two(){forced|=m;}
        if m&reserved==0{lower+=1;reserved|=m;if lower>*best{return}}
        while m!=0{weight[m.trailing_zeros()as usize]+=1;m&=m-1;}
    }
    let pick=if forced!=0{forced}else{1<<weight.iter().enumerate().max_by_key(|&(_,x)|x).unwrap().0};
    let rest=available&!pick;
    if n+pick.count_ones()<=*best{
        let pending:Vec<_>=edges.iter().copied().filter(|e|e&pick==0).collect();
        walk(&pending,taken|pick,rest,best,plans);
    }
    if forced==0{walk(edges,taken,rest,best,plans)}
}
fn search(edges:&[Edge],allowed:u64)->BTreeSet<u64>{
    let mut best=49;
    let mut plans=BTreeSet::new();
    let mut masks:Vec<_>=edges.iter().map(|e|e.mask).collect();
    masks.sort_by_key(|e|e.count_ones());
    walk(&masks,0,allowed,&mut best,&mut plans);
    plans
}
fn print_edges(rows:&[Edge],wide:usize,name:usize,anchor:usize){
    for e in rows{println!("1 {wide} {name} {anchor} {} {} {}",e.mask,e.count,e.first);}
}
// Cost to decide the conjunction of the two claims using comparison results.
// Accumulate agreements, disagreements and visible losses, then reconstruct
// which histories can still explain these totals. Return the shortest worst
// continuation without a chosen horizon. Physical positions are single use.
#[derive(Copy,Clone,Hash,PartialEq,Eq,Default)]
struct File{counts:[[u8;3];3]}
const NO:u8=90;
struct Search{
    columns:[usize;3],sizes:[u8;3],t:u8,e:u8,
    table:std::collections::HashMap<File,u8>
}
impl Search{
 fn solve(&mut self,x:File)->u8{
    if let Some(&v)=self.table.get(&x){return v}
    let mut alive=[true;4];
    for (k,v)in alive.iter_mut().enumerate(){
        let mut cost=0;
        for j in 0..3{cost+=x.counts[j][1-((self.columns[j]>>k)&1)]}
        *v=cost<=self.t;
    }
    if !alive[0]||!alive[1..].iter().any(|&b|b){return 0}
    let mut best=NO;
    let blanks:u8=x.counts.iter().map(|z|z[2]).sum();
    for j in 0..3{
        if x.counts[j].iter().sum::<u8>()==self.sizes[j]{continue}
        let mut high=0;
        for reply in 0..if blanks<self.e{3}else{2}{
            let mut y=x;y.counts[j][reply]+=1;
            high=high.max(self.solve(y)+1);
            if high>=best{break}
        }
        best=best.min(high);
    }
    self.table.insert(x,best);
    best
 }
}
fn choose(n:u64,k:u64)->u64{
    let mut r=1;for i in 1..=k{r=r*(n+1-i)/i}r
}
fn compare_sheets(data:&[(u64,u32)],xs:&[usize],ys:&[usize]){
    let mut d=[None;4];
    for &x in xs{for &y in ys{
        let k=usize::from(data[x].1!=0)+2*usize::from(data[y].1!=0);
        let mask=data[x].0^data[y].0;
        assert_eq!(*d[k].get_or_insert(mask),mask);
        println!("5 {x} {y} 0 0 {mask} {k}");
    }}
    let cases=d.map(Option::unwrap);
    let mut classes=std::collections::BTreeMap::new();
    for i in 0..48{
        let mut col=0usize;
        for (j,mask) in cases.iter().enumerate(){col|=(((mask>>i)&1u64)as usize)<<j}
        *classes.entry(col).or_insert(0u8)+=1;
    }
    let size=|n|u64::from(*classes.get(&n).unwrap());
    let(mut totals,mut fixed)=([[0u64;10];49],[usize::MAX;19]);
    let (a,b,c,u)=(size(6),size(10),size(12),size(0));
    assert_eq!(a+b+c+u,48);
    for i in 0..=a{for j in 0..=b{for k in 0..=c{
        let spread=(i+j).min(i+k).min(j+k)as usize;
        let count=choose(a,i)*choose(b,j)*choose(c,k);
        for left in 0..=u{
            totals[(i+j+k+left)as usize][spread]+=count*choose(u,left);
        }
    }}}
    for (k,bucket)in totals.iter().enumerate(){for (m,&how)in bucket.iter().enumerate(){
        if how>0{
            for z in &mut fixed[..=m]{*z=(*z).min(k)}
            println!("6 {k} {m} 0 0 {how} 0")
        }
    }}
    let mut search=Search{columns:[6,10,12],sizes:[a as u8,b as u8,c as u8],t:0,e:0,table:Default::default()};
    for t in 0..=4usize{for e in 0..=9usize{
        let dist=2*t+e+1;
        let fresh=t+e+t+1+(t+2)/2;
        let list=dist+(dist+1)/2;
        println!("7 0 {t} {e} 0 {fresh} {list}");
        let naive=fixed[dist];
        if naive==usize::MAX{println!("7 1 {t} {e} 0 0 0");continue}
        search.table.clear();search.t=t as u8;search.e=e as u8;
        let price=search.solve(File::default());
        assert!(price<=naive as u8);
        println!("7 1 {t} {e} 0 {price} {naive}");
    }}
}

fn main(){
    let data:Vec<_>=(0..COUNT).map(|w|host::read(w as u32)).collect();
    let mut good=vec![];
    for (w,&(out,fail))in data.iter().enumerate(){
        println!("0 {w} 0 0 0 {out} {fail}");
        if fail==0{good.push(w)}
    }
    for want in 0..2{
        let mut global:[Vec<Edge>;2]=[vec![],vec![]];
        for &x in &good{
            let mut local:[Vec<Edge>;2]=[vec![],vec![]];
            for (y,&(out,failed))in data.iter().enumerate(){
                if x==y || (want==0&&failed==0){continue}
                let edge=Edge{mask:out^data[x].0,count:1,first:x*COUNT+y};
                add(&mut local[1],edge);
                if failed.count_ones()<2{add(&mut local[0],edge)}
            }
            for mode in 0..2{
                for &edge in &local[mode]{add(&mut global[mode],edge)}
                print_edges(&local[mode],mode,want,x);
            }
            let mut shortest=49;
            let mut choices=BTreeSet::new();
            for row in &local[1]{
                if local[0].iter().any(|edge|edge.mask==row.mask){continue}
                for m in search(&local[0],ALL&!row.mask){
                    if m.count_ones()<shortest{shortest=m.count_ones();choices.clear();}
                    if m.count_ones()==shortest{choices.insert(m);}
                }
            }
            for m in choices{
                let mut n=0;let mut first=COUNT;
                for (i,&(v,e))in data.iter().enumerate(){
                    if (data[x].0^v)&m==0&&e!=0{
                        assert!(e.count_ones()>=2);n+=1;first=first.min(i)
                    }
                }
                assert!(n>0);
                println!("3 {want} {x} {m} 0 {n} {first}");
            }
        }
        for (mode,rows)in global.iter().enumerate(){
            print_edges(rows,mode,want,0);
            for omit in [0,12,24,36,48]{
                let mut list=search(rows,if omit==0{ALL}else{ALL&!(1<<(omit-1))});
                if list.is_empty(){list.insert(0);}
                for m in list{println!("2 {mode} {want} {omit} {m} {} 0",m.count_ones())}
            }
        }
    }
    let mut files=[vec![],vec![]];
    for(k,form)in [[3,7,9,10,22,23,27,35,42,43],[3,8,9,10,22,23,30,35,42,43]].iter().enumerate(){
        for (w,&(out,failed))in data.iter().enumerate(){
            let value=form.iter().fold(0,|v,i|2*v+((out>>i)&1));
            if value==0b1111010111{files[k].push(w);println!("4 {k} {w} 0 0 {out} {failed}")}
        }
    }
    compare_sheets(&data,&files[0],&files[1]);
}
