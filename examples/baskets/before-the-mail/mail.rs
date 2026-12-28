//! Finite checks against sorted intersections. The first block is the shared shape inventory.
use std::io::{self,BufRead};
use std::collections::{BTreeMap,BTreeSet};
type Bag=Vec<u32>;
type Pair=(Bag,Bag);
struct Profile { rows:Bag, packet:Pair, count:usize, bits:[u8;3] }
fn bag(s:&str)->Option<Bag> {
    if s=="-"{return Some(Vec::new());}
    let mut v=vec![];
    for x in s.split(','){
        if x.starts_with('0')||x.len()>7||!x.bytes().all(|c|c.is_ascii_digit()){return None;}
        let n=x.parse::<u32>().ok()?;
        if !(1..=1000000).contains(&n){return None;}
        v.push(n);
    }
    v.sort_unstable();
    Some(v)
}
fn render(v:&[u32])->String{v.iter().map(u32::to_string).collect::<Vec<_>>().join(",")}
fn profile(rows:Bag)->Profile{
    let count:usize=rows.iter().map(|&n|if n%2==0{n}else{n/2+1}).sum::<u32>()as usize;
    let odd=rows.iter().filter(|&&n|n%2==1).count();
    assert!(count<=25&&odd>=3&&odd%2==1&&rows.iter().all(|&v|v>=2));
    let m:u32=rows.iter().filter(|&&n|n%2==0).map(|&n|n/2+1).product();
    let mut a=Vec::new();let mut b=Vec::new();
    for &n in &rows{
        let f=n/2+1;
        if n%2==0{for j in 1..f{a.extend([j*(m/f);2]);}}
        else{for j in 1..=f{b.push(m*j*(f+1-j));}}
    }
    a.sort_unstable();b.sort_unstable();
    let bits=[(count%2)as u8,(rows.iter().filter(|&&n|n==5).count()%2)as u8,(rows.len()%2)as u8];
    Profile{rows,packet:(a,b),count,bits}
}
fn price(a:&Bag,b:&Bag)->usize{
    let(mut i,mut j,mut common)=(0,0,0);
    while i<a.len()&&j<b.len(){
        if a[i]<b[j]{i+=1;}else if a[i]>b[j]{j+=1;}else{i+=1;j+=1;common+=1;}
    }
    a.len().max(b.len())-common
}
fn distance(a:&Pair,b:&Pair)->usize{price(&a.0,&b.0)+price(&a.1,&b.1)}
fn graph(data:&[Profile])->Vec<String>{
    let mut links=vec![Vec::<usize>::new();data.len()];
    for (i,p) in data.iter().enumerate(){
        for (j,q) in data[..i].iter().enumerate(){
            if p.count.abs_diff(q.count)>3{continue;}
            let d=distance(&p.packet,&q.packet);
            assert!(d>=3);
            if d==3{links[i].push(j);links[j].push(i);}
        }
    }
    let mut home=vec![usize::MAX;data.len()];
    for root in 0..data.len(){
        if home[root]!=usize::MAX{continue;}
        let mut open=vec![root];home[root]=root;
        while let Some(k)=open.pop(){
            for &j in &links[k]{
                if home[j]==usize::MAX{home[j]=root;open.push(j);}
            }
        }
    }
    data.iter().enumerate().map(|(i,p)|{
        let a=links[i].iter().map(usize::to_string).collect::<Vec<_>>().join(",");
        let [s,v,c]=p.bits;
        format!("{} {} {s}{v}{c} {}",home[i],p.count,if a.is_empty(){"-"}else{&a})
    }).collect()
}
fn judge(data:&[Profile],fields:&[&str])->Option<String>{
    let [mode,wire,x,y]=*fields else{return None;};
    let received=(bag(x)?,bag(y)?);
    let n=received.0.len()+received.1.len();
    if n>23{return None;}
    let ok=match mode{
        "plain"=>wire=="-",
        "named"=>matches!(wire,"00"|"01"|"10"|"11"),
        "slips"|"fives"|"chains"|"pooled"=>matches!(wire,"0"|"1"),
        _=>false
    };
    if !ok{return None;}
    let mut options=vec![];
    for p in data{
        if n.abs_diff(p.count)>2{continue;}
        let cost=distance(&p.packet,&received);
        if cost>2{continue;}
        let [s,v,c]=p.bits;
        let allowed=match mode{
            "plain"=>vec!["-".into()],
            "slips"=>vec![s.to_string()],
            "fives"=>vec![v.to_string()],
            "chains"=>vec![c.to_string()],
            "pooled"=>vec![s.to_string(),v.to_string()],
            "named"=>vec![format!("0{s}"),format!("1{v}")],
            _=>unreachable!()
        };
        let mut score=BTreeMap::<usize,BTreeSet<String>>::new();
        for a in allowed{
            let different=a.bytes().zip(wire.bytes()).filter(|(x,y)|x!=y).count();
            score.entry(cost+different).or_default().insert(a);
        }
        let (&total,choices)=score.first_key_value().unwrap();
        if total<=2{
            options.push((total,&p.rows,cost,choices.iter().cloned().collect::<Vec<_>>().join(",")));
        }
    }
    options.sort();
    let decision=match options.first(){
        None=>"outside",
        Some((2,_,_,_))=>"hold",
        _ if options.len()==1=>"file",
        _=>"conflict"
    };
    let mut reply=String::from(decision);
    for (total,rows,cost,choices)in options{
        reply.push_str(&format!(" {}:{cost}:{total}:{choices}",render(rows)));
    }
    Some(reply)
}
fn main()->io::Result<()>{
    let mut lines=io::stdin().lock().lines();
    let n=lines.next().unwrap()?.parse::<usize>().unwrap();
    assert_eq!(n,5074);
    let rows:Vec<_>=lines.by_ref().take(n).map(|l|profile(bag(&l.unwrap()).unwrap())).collect();
    assert_eq!(rows.len(),n);
    let answers=graph(&rows);
    for line in lines{
        let v=line?;
        let fields=v.split(' ').collect::<Vec<_>>();
        let a=match fields.as_slice(){
            ["node",i]=>i.parse::<usize>().ok().and_then(|id|answers.get(id)).cloned(),
            z=>judge(&rows,z)
        };
        println!("{}",a.unwrap_or_else(||"invalid".into()));
    }
    Ok(())
}
