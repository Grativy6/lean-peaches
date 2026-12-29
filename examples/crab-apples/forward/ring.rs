use std::io::{self, Read};

fn ring(d: i64) -> Vec<i64> {
    let mut rows = Vec::new();
    // On the circle put u=4x-13d, v=4y-4d and w=4z-2d.
    // Its plane fixes u+v. Twice its squared radius then fixes (u-v)^2.
    for z in -2*d..=3*d {
        let w = 4*z-2*d;
        let sum = -w/2;
        let disc = 2*(45*d*d-w*w)-sum*sum;
        if disc < 0 {continue;}
        let k = disc.isqrt();
        if k*k != disc {continue;}
        for diff in [-k,k] {
            let a = sum+diff+26*d;
            let b = sum-diff+8*d;
            if a%8==0 && b%8==0 {
                let (x,y) = (a/8,b/8);
                // No sideways kick iff the impulse attains its minimum length.
                rows.push([x,y,z,i64::from(x*x+y*y+z*z==9*d*d)]);
            }
        }
    }
    rows.sort_unstable();
    rows.dedup();
    let mut out=vec![rows.len() as i64];
    out.extend(rows.into_iter().flatten());
    out
}
fn main() {
    let mut input=String::new();
    io::stdin().read_to_string(&mut input).unwrap();
    for line in input.lines() {
        let d=line.parse::<i64>().unwrap();
        assert!(d>0 && d<=128 && d%2==0);
        println!("{}",ring(d).iter().map(ToString::to_string).collect::<Vec<_>>().join(" "));
    }
}
