//! Keep 17-bit angular addresses. Sorting the delivered messages groups compatible steps.
mod dial;
mod lattice;
use std::io::{self,Read,Write};
fn main(){
    let mut q=String::new();io::stdin().take(40).read_to_string(&mut q).unwrap();
    let(kind,m)=(106..=108).flat_map(|k|[1,3,6,10,17,42,87,100,1000,10000].into_iter().map(move|s|(k,s)))
        .find(|(k,s)|q==format!("F{k}.{s}\n")).unwrap_or_else(||std::process::exit(2));
    let mut observations=vec![];let mut result=vec![-1i32;65535];
    for n in 1..=65535{
        let points=lattice::sector(n);
        if points.is_empty(){continue}
        let record:Vec<usize>=match kind{
            106=>vec![],
            107=>vec![points.len()],
            _=>points.iter().map(|(a,b)|(131072*a/(a+b))%131072).collect()
        };
        observations.push(((dial::dial(n,m),record),n));
    }
    observations.sort_unstable();
    let mut i=0;
    while i<observations.len(){
        let (ref key,n)=observations[i];result[n-1]=0;i+=1;
        while i<observations.len()&&&observations[i].0==key{
            result[observations[i].1-1]=n as i32;i+=1;
        }
    }
    let mut bytes=vec![];for v in result{bytes.extend(v.to_le_bytes())}
    io::stdout().write_all(&bytes).unwrap()
}
