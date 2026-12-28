//! Reconstruct the core and petals from the masks. Check the lower bound directly without reading the triangle atlas.
//! The bit functions see a single raw record, never the actual core.
use std::io::{self, Read, Write};
use std::collections::BTreeMap;
fn reject()->! { eprintln!("expected a 96-team census");std::process::exit(2) }
fn interview(x:[u16;4], teams:&[u16])->(u16,String,String) {
    if teams.len()==1 {return (teams[0],"-".into(),"-".into())}
    let base=teams.iter().fold(2047u16,|m,c|m&c);
    let symbol=|row:u16| {
        let t=teams.iter().enumerate().fold(0usize, |b,(i,c)| if row&(c^base)!=0{b|1<<i}else{b});
        match t {
            3|6|18=>0u8, 5|9=>1, 17|20=>2, 10|12|24=>3, _=>unreachable!()
        }
    };
    let v=x.map(symbol);
    let m=v.map(|s|s/2);
    let i=match m.iter().sum::<u8>(){
        1=>usize::from(v[2]%3==0 && v[3]%3==0),
        2=>2,
        3=>if v[2]&v[3]&1==1{3}else{4},
        _=>unreachable!()
    };
    (teams[i],format!("{}{}{}{}{}{}",m[0],m[1],m[2],m[3],v[2]&1,v[3]&1),"ABCDCD".into())
}
fn permutations(left:Vec<usize>)->Vec<Vec<usize>> {
    if left.is_empty(){return vec![vec![]]}
    let mut out=Vec::new();
    for &k in &left{
        for mut tail in permutations(left.iter().copied().filter(|x|*x!=k).collect()){
            tail.insert(0,k);out.push(tail);
        }
    }
    out
}

fn search() {
    // All assignments of four distinct spokes, with the center chosen first.
    let edges:Vec<_>=(0..5).flat_map(|a|(a+1..5).map(move|b|(a,b))).collect();
    let edge=|a:usize,b:usize|edges.iter().position(|&p| p==(a.min(b),a.max(b))).unwrap();
    let perm=permutations((0..5).collect());
    let deck:Vec<_>=perm.iter().map(|p|[p[0],edge(p[0],p[1]),edge(p[0],p[2]),
                                     edge(p[0],p[3]),edge(p[0],p[4])]).collect();
    let mut pairs=vec![];
    for x in &deck { for y in &deck {
        if x[0]<y[0] && x[1]==y[1] {pairs.push((*x,*y));}
    }}
    assert_eq!(pairs.len(),360);
    // Quotient just the first binary test by vertex renaming and bit inversion.
    let mut tests=std::collections::BTreeSet::new();
    for m in 0usize..1024 {
        let key=perm.iter().map(|p|{
            let w=edges.iter().enumerate().fold(0usize,|w,(j,&(a,b))|
                w|(((m>>j)&1)<<edge(p[a],p[b])));
            w.min(1023^w)
        }).min().unwrap();
        tests.insert(key);
    }
    assert_eq!(tests.len(),18);
    let mut groups=0;
    for (k,l) in [(2,2),(2,3),(3,2),(3,3),(3,4)] {
        for &a in &tests {
            for b in 0usize..512 {
                // A last test must assign opposite answers to every linked pair.
                let mut adj=[0u16;10];
                for &(x,y) in &pairs {
                    if (a>>x[2]^a>>y[2])&1==0 && (b>>x[k]^b>>y[k])&1==0 {
                        adj[x[l]]|=1<<y[l];adj[y[l]]|=1<<x[l];
                    }
                }
                assert!((0..10).any(|i|(0..i).any(|j|adj[i]>>j&1==1 && adj[i]&adj[j]!=0)));
                groups+=1;
            }
        }
    }
    assert_eq!(groups,46080);
    println!("One full record plus three fixed replies | 46080 normalized checks | 0 successes");
}
fn main(){
    let mut raw=String::new();
    if io::stdin().take(4097).read_to_string(&mut raw).is_err() || raw.len()>4096 {reject()}
    let mut pools=BTreeMap::<u16,Vec<u16>>::new();
    for line in raw.lines(){
        let pair:Vec<u16>=line.split_whitespace().map(|s|s.parse::<u16>().unwrap_or_else(|_|reject())).collect();
        if pair.len()!=2 {reject()}
        let (u,c)=(pair[0],pair[1]);
        if u>=2048 || u.count_ones()!=8 || c.count_ones()!=4 || u&c!=c {reject()}
        let list=pools.entry(u).or_default();
        if list.contains(&c){reject()}
        list.push(c);
    }
    if pools.len()!=32 || pools.values().map(Vec::len).sum::<usize>()!=96 {reject()}
    for ts in pools.values_mut(){
        ts.sort_unstable();
        if ts.len()!=1 && !(ts.len()==5 && ts.iter().fold(2047u16,|m,c|m&c).count_ones()==3){reject()}
    }
    search();
    let mut out=io::BufWriter::new(io::stdout().lock());
    for (u,ts) in pools{
        for &c in &ts{
            let rs:Vec<_>=(0..11).map(|i|1u16<<i).filter(|b|b&(u^c)!=0).map(|b|b|c).collect();
            for &a in &rs {for &b in &rs {if b==a{continue}
                for &z in &rs {if z==a || z==b{continue}
                    let d=rs.iter().copied().find(|v|*v!=a && *v!=b && *v!=z).unwrap();
                    let (answer,word,route)=interview([a,b,z,d],&ts);
                    writeln!(out,"{u} {c} {a} {b} {z} {d} {answer} {word} {route}").unwrap();
                }
            }}
        }
    }
    out.flush().unwrap();
}
