mod dial;
use std::io::{self,Read,Write};
use dial::dial;
fn locate(m:usize,top:usize,sector:bool)->(usize,usize){
    // Sort by the delivered key, separate from the Python table in arrival order.
    let mut data:Vec<_>=(1..=top).map(|i|{let(j,r)=dial(i,m);(if sector{j}else{0},r,i)}).collect();
    data.sort_unstable();
    data.windows(2).filter(|pair|pair[0].0==pair[1].0&&pair[0].1==pair[1].1)
        .map(|p|(p[1].2,p[0].2)).min().map(|(y,x)|(x,y)).unwrap_or_default()
}
fn main(){
    let mut raw=String::new();io::stdin().take(32).read_to_string(&mut raw).unwrap();
    let mut out=Vec::new();
    if raw=="H\n"{
        for m in 1..1559{
            let (x,y)=locate(m,4449,true);out.extend((x as u16).to_le_bytes());out.extend((y as u16).to_le_bytes())
        }
    }else{
        let m=[1,3,5,6,10,87,100,1000,10000].into_iter().find(|v|raw==format!("D{v}\n")).unwrap_or_else(||std::process::exit(2));
        let (a,b)=locate(m,m+2,false);let (_,j)=locate(m,6*(m+1)+1,true);
        assert!(b>0&&j>0);out.extend((a as u32).to_le_bytes());out.extend((b as u32).to_le_bytes());
        for n in 1..=j{let(s,r)=dial(n,m);out.push(s);out.extend(r.to_le_bytes())}
    }
    io::stdout().write_all(&out).unwrap()
}
