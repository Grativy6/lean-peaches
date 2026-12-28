//! Receiver for a list of null spots. No centers, angles, seed order or floret data.
use std::io::{self, Read};
type Spot=(i64,i64);
fn best(points:&[Spot],width:i64)->(usize,i64,i64,i64){
    if points.is_empty(){return (0,1,0,0)}
    let mut normals=vec![(1,0),(0,1)];
    for (i,&(x,y)) in points.iter().enumerate(){
        for &(u,v) in &points[..i]{
            if x!=u || y!=v{normals.push((v-y,x-u));}
        }
    }
    let mut answer=(0,1,0,0);
    for (u,v) in normals{
        let mut values:Vec<i64>=points.iter().map(|&(x,y)|x*u+y*v).collect();
        values.sort_unstable();
        let margin=(u.abs()+v.abs())*width;
        let mut first=0;
        for last in 0..values.len(){
            while values[last]-values[first]>margin {first+=1;}
            let n=last+1-first;
            if n>answer.0{answer=(n,u,v,values[first]+values[last]);}
        }
    }
    answer
}

fn parse(data:&str)->Result<Vec<Spot>,&'static str>{
    let mut out=Vec::new();
    let number=|t:&str|t.parse::<i64>().ok().filter(|x|(-10000..=10000).contains(x)).ok_or("coordinate");
    for line in data.lines(){
        if out.len()>=200{return Err("too many points")}
        let (x,y)=line.split_once(',').ok_or("two coordinates")?;
        let p=(number(x)?,number(y)?);
        if out.contains(&p){return Err("repeat point")}
        out.push(p);
    }
    Ok(out)
}
fn main(){
    let mut raw=String::new();
    if io::stdin().take(8193).read_to_string(&mut raw).is_err()||raw.len()>8192 {
        eprintln!("invalid input");std::process::exit(2)
    }
    let pts=parse(&raw).unwrap_or_else(|e|{eprintln!("{e}");std::process::exit(2)});
    for w in [0,1]{
        let (count,u,v,h)=best(&pts,w);
        println!("{w} {count} {u} {v} {h}");
    }
}
