//! Chronological wall labels without solving for time. Two ascending arcs
//! have the same next crossing iff they agree at the next lattice corner.
use std::io::{self,Read,Write};
const GRID: i128=2_000_000;
const H:[i128;6]=[290,-1623,-245,-198825,274110,-131857839];
const E:[i128;6]=[-217965913270000,-2625740000000000,-36910000000000000,
    7903944368324118600,-23137869563400000000,-8435200618331819340687];

fn sign(c:&[i128;6],x:i128,y:i128)->i8 {
    let [a,b,k,d,e,f]=*c;
    ((a*x+b*y+d*GRID)*x+(k*y+e*GRID)*y+f*GRID*GRID).signum() as i8
}
fn trace(change:i128)->Result<Vec<u8>,String>{
    if !(-10_000_000..=10_000_000).contains(&change){return Err("range".into())}
    let mut rival=E;
    rival[5]+=change;
    let start_x=(16389537*GRID).div_euclid(19418);
    let start_y=(-8409999*GRID).div_euclid(97090);
    let end_x=(202579217873*GRID).div_euclid(239698092);
    let end_y=(-20654479409*GRID).div_euclid(239698092);
    let (mut x,mut y)=(start_x,start_y);
    let mut order=Vec::with_capacity((end_x-start_x+end_y-start_y) as usize);
    while x<end_x||y<end_y{
        let bit=if x==end_x {1} else if y==end_y {0} else {
            let p=sign(&H,x+1,y+1);
            let q=sign(&rival,x+1,y+1);
            if p==0||q==0||p!=q{return Err(format!("different {} {} {}",order.len()+1,x+1,y+1))}
            if p<0 {0} else {1}
        };
        order.push(bit);
        if bit==0{x+=1}else{y+=1}
    }
    Ok(order)
}
fn main(){
    let mut input=String::new();
    if io::stdin().take(65).read_to_string(&mut input).is_err()||input.len()>64{
        eprintln!("size");std::process::exit(2)
    }
    match input.trim().parse::<i128>().map_err(|_|String::from("integer")).and_then(trace){
        Ok(v)=>io::stdout().write_all(&v).unwrap(),
        Err(e)=>{eprintln!("{e}");std::process::exit(2)}
    }
}
