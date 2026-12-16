//! Bounds for a fixed additive contribution per surviving residue modulo seven.
//! Build with rustc --edition=2021 -O search.rs. No external crates.
//! Each rejected prefix already equates two genuine observations with
//! different targets. Its unassigned weights cannot repair that equality.

use std::collections::BTreeSet;

const WEIGHTS: [[u16; 6]; 3] = [
    [2,3,4,8,16,32], [1,2,4,8,17,33], [1,2,4,8,16,34]
];
const ORDER: [usize; 7] = [1,0,2,4,5,3,6];

#[derive(Clone,Copy,Debug,PartialOrd,Ord,Eq,PartialEq)]
struct Row {
    design: usize,
    loss: usize,
    // Each missing value contributes a residue. Never drop a repeated one.
    digits: [usize; 5],
}

fn fixtures() -> Vec<Row> {
    let mut distinct=BTreeSet::new();
    let mut total=0;
    for (design,weights) in WEIGHTS.iter().enumerate() {
        let mut values=vec![0u16];
        for &weight in weights {
            for i in 0..values.len() {
                values.push(values[i]+weight);
            }
        }
        values.sort_unstable();
        assert_eq!(values.len(),64);
        assert!(values.windows(2).all(|v|v[0]<v[1]));
        assert_eq!(values[63],65);
        for loss in 0..=3 {
            let starts=if loss==0 {1} else {65-loss};
            for pos in 0..starts {
                let mut digits=[7;5];
                let mut used=0;
                for v in 0..=65 {
                    if let Ok(i)=values.binary_search(&v) {
                        if !(pos..pos+loss).contains(&i) { continue; }
                    }
                    digits[used]=(v%7) as usize;
                    used+=1;
                }
                assert_eq!(used,loss+2);
                digits.sort_unstable();
                distinct.insert(Row{design,loss,digits});
                total+=1;
            }
        }
    }
    assert_eq!(total,570);
    for (i,n) in [25,28,25].into_iter().enumerate() {
        assert_eq!(distinct.iter().filter(|r|r.design==i).count(),n);
    }
    distinct.into_iter().collect()
}

#[derive(Clone,Copy)]
struct Visit {
    design: usize,
    tag: usize,
    index: [usize;5],
}

struct Audit {
    q: u32,
    by_last: [Vec<Visit>;7],
    rejected: [u64;7],
    winners: Vec<[u32;7]>,
}

impl Audit {
    fn new(rows:&[Row],q:u32,length:bool)->Self {
        let mut by_last:[Vec<Visit>;7]=Default::default();
        let mut inverse=[0;8];
        for (p,j) in ORDER.into_iter().enumerate() {inverse[j]=p;}
        for row in rows {
            let p=row.digits.iter().map(|&digit|inverse[digit]).max().unwrap();
            let v=Visit{design:row.design,tag:if length{row.loss}else{0},index:row.digits};
            by_last[p].push(v);
        }
        assert_eq!(by_last.iter().map(Vec::len).sum::<usize>(),rows.len());
        Self{q,by_last,rejected:[0;7],winners:Vec::new()}
    }

    fn walk(&mut self, at:usize, w:&mut [u32;8], seen:[[u32;3];4]) {
        // The padding slot w[7] is always zero. No genuine weight is fixed.
        for x in 0..self.q {
            w[ORDER[at]]=x;
            let mut now=seen;
            let mut conflict=false;
            for v in &self.by_last[at] {
                let [a,b,c,d,e]=v.index;
                let z=(w[a]+w[b]+w[c]+w[d]+w[e])%self.q;
                let bit=1u32<<z;
                let colors=&mut now[v.tag];
                let i=v.design;
                if (colors[(i+1)%3]|colors[(i+2)%3])&bit!=0 {
                    conflict=true;
                    break
                }
                colors[i]|=bit;
            }
            if conflict {
                self.rejected[at]+=1;
            } else if at==6 {
                self.winners.push(w[..7].try_into().unwrap());
            } else {
                self.walk(at+1,w,now);
            }
        }
    }
}

fn main() {
    let rows=fixtures();
    for length in [false,true] {
        let mode=if length{"known"}else{"alone"};
        for q in 1..=if length{21}else{26} {
            let mut audit=Audit::new(&rows,q,length);
            audit.walk(0,&mut [0;8],[[0;3];4]);
            let total=u64::from(q).pow(7);
            let ruled_out=audit.rejected.iter().enumerate()
                .map(|(i,&c)|c*u64::from(q).pow(6-i as u32)).sum::<u64>();
            assert_eq!(ruled_out+audit.winners.len() as u64,total);
            println!("{} {} {} {} {:?}",mode,q,total,audit.winners.len(),audit.rejected);
            for w in audit.winners {
                println!("rule {} {} {:?}",mode,q,w)
            }
        }
    }
}
