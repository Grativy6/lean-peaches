//! A local snapshot experiment. Supply two four-office grant rows, separated by whitespace.
//! Quotas are absolute across versions. No prior issuance is erased.
use std::io::{self,BufRead};
type Row = [u32;4];

fn total(x:Row) -> u32 {x.iter().sum()}
fn mix(x:Row,y:Row,mask:u32) -> Row {
    std::array::from_fn(|i| if mask & (1 << i)==0 { x[i] } else { y[i] })
}
fn peak(x:Row,y:Row) -> u32 {
    (0..16).map(|m|total(mix(x,y,m))).max().unwrap()
}
fn spent(x:Row,y:Row)->(u32,u32) {
    let (mut possible,mut impossible)=(0,0);
    let [a,b,c,d]=x;
    for i in 0..=a { for j in 0..=b { for k in 0..=c { for l in 0..=d {
        let used=[i,j,k,l];
        if (0..4).any(|u|used[u]>y[u]) {impossible+=1}else{possible+=1}
    }}}}
    (possible, impossible)
}
fn read(line:&str)->Option<String>{
    let nums=line.split_whitespace().map(str::parse::<u32>).collect::<Result<Vec<_>,_>>().ok()?;
    if nums.len()!=8 || nums.iter().any(|&x|x>9){return None}
    let old:Row=nums[..4].try_into().ok()?;
    let new:Row=nums[4..].try_into().ok()?;
    if total(old)!=9 || total(new)!=9 {return None;}
    let middle:Row=std::array::from_fn(|i|old[i].min(new[i]));
    let direct=peak(old,new);
    let first=peak(old,middle);
    let second=peak(middle,new);
    let (valid,blocked)=spent(old,new);
    let failed=(0..16).filter(|&mask|total(mix(old,new,mask))>9).count();
    let m=middle.map(|x|x.to_string()).join(",");
    Some(format!("{m} {direct} {first} {second} {failed} {valid} {blocked}"))
}
fn main()->io::Result<()>{
    for line in io::stdin().lock().lines(){
        println!("{}",read(&line?).unwrap_or_else(||"invalid".to_owned()));
    }
    Ok(())
}
