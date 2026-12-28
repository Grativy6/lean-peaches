//! Place the seven nonzero 3-bit vectors on the seven receipt names.
//! Generate lines through vector addition and keep distinct label sets.
//! Independently count nearby rows by walking every target's neighbors.
#![forbid(unsafe_code)]
use std::collections::BTreeSet;
fn place(i: usize, a: &mut [usize;7], out: &mut BTreeSet<Vec<usize>>) {
    if i < 7 {
        for j in i..7 {
            a.swap(i,j);
            place(i+1,a,out);
            a.swap(i,j);
        }
    } else {
        let mut xs = vec![127];
        for u in 0..7 {
            for v in (u+1)..7 {
                for w in (v+1)..7 {
                    if a[u]^a[v]^a[w] == 0 {
                        let triple = (1<<u)|(1<<v)|(1<<w);
                        xs.extend([triple,127-triple]);
                    }
                }
            }
        }
        xs.sort_unstable();
        assert_eq!(xs.len(),15);
        out.insert(xs);
    }
}
fn main(){
    let mut out=BTreeSet::new();
    place(0,&mut [1,2,3,4,5,6,7],&mut out);
    for rows in out {
        let id=rows.iter().map(usize::to_string).collect::<Vec<_>>().join(",");
        let mut histogram=[0usize;128];
        histogram[0]=1;
        for x in &rows {histogram[*x]+=1;}
        for d in 0..8 {
            if d>0 {
                histogram[1<<(d-1)]+=1;
                for x in &rows {histogram[*x ^ (1<<(d-1))]+=1;}
            }
            let mut layers=String::new();
            for s in 0..128 {
                let k=histogram[s]+(0..7).map(|i|histogram[s^(1<<i)]).sum::<usize>();
                layers.push(char::from_digit(k as u32,10).unwrap());
            }
            assert_eq!(histogram.iter().max(),Some(&1));
            let labels=histogram.iter().enumerate().filter_map(|(i,v)|(*v>0 && i!=0).then(||i.to_string())).collect::<Vec<_>>().join(",");
            println!("{id} {d} {labels} {layers}");
        }
    }
}
