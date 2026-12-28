//! Read a scale ratio plus ten old/new integer tick pairs. Use doubled units.
//! Each printed coordinate spans a closed interval. Intersect intervals literally.
//! Price the adverse point of each admissible choice with three signed minors.
use num_bigint::BigInt as Z;
use std::io::{self,Read};

fn minor(m:&[[Z;5];4],skip:usize)->Z {
    // Expansion by two rows, using complementary two-column minors.
    let rows:Vec<_>=(0..5).filter(|&i| i!=skip).collect();
    let part=|r:usize,i:usize,j:usize|->Z {
        let (x,y)=(rows[i],rows[j]);
        &m[r][x]*&m[r+1][y]-&m[r][y]*&m[r+1][x]
    };
    let mut total=Z::ZERO;
    for i in 0..4 {
        for j in i+1..4 {
            let rem:Vec<_>=(0..4).filter(|&y| y!=i&&y!=j).collect();
            let value=part(0,i,j)*part(2,rem[0],rem[1]);
            if (i+j)%2==1 {total+=value} else {total-=value}
        }
    }
    total
}
fn measure(t:[i128;10])->(Z,Z) {
    let m:[[Z;5];4]=std::array::from_fn(|i| {
        let x=Z::from(t[2*i+2]-t[0]);
        let y=&x+Z::from(20*(t[2*i+3]-t[1]));
        [&x*&x,&x*&y,&y*&y,x,y]
    });
    let (a,b,c)=(minor(&m,0),-minor(&m,1),minor(&m,2));
    let delta=&b*&b-4*&a*c;
    (a,delta)
}
fn read(line:&str)->Option<String>{
    let numbers=line.split_ascii_whitespace().map(|s|s.parse::<i64>().ok().map(i128::from)).collect::<Option<Vec<_>>>()?;
    if numbers.len()!=21 || !matches!(numbers[0],10|100|1000|10000){return None}
    let rate=numbers[0];
    let mut corner=[0i128;10];
    let mut stop=[0i128;10];
    let mut active=0usize;
    for j in 0..10 {
        let (c,f)=(2*rate*numbers[1+2*j],2*numbers[2+2*j]);
        let (lo,hi)=((c-rate).max(f-1),(c+rate).min(f+1));
        let up=matches!(j%4,0|3);
        if lo>=hi || (up && lo!=f-1)||(!up && hi!=f+1){return None}
        corner[j]=if up{f+1}else{f-1};
        stop[j]=if up{hi}else{lo};
        if stop[j]!=corner[j]{active|=1<<j}
    }
    let mut out=format!("{active}\n");
    for mask in 0..1024usize {
        if mask & !active !=0 {continue}
        let point=std::array::from_fn(|i|if mask&(1<<i)==0 {corner[i]}else{stop[i]});
        let (a,d)=measure(point);
        out+=&format!("{mask} {a} {d}\n");
    }
    Some(out)
}
fn main(){
    let mut raw=String::new();
    if io::stdin().take(1025).read_to_string(&mut raw).is_err()||raw.len()>1024||raw.lines().count()!=1{
        std::process::exit(2)
    }
    match read(&raw){Some(msg)=>print!("{msg}"),None=>std::process::exit(2)}
}
