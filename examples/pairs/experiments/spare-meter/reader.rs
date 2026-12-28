// Recover the target through two intersecting lines. No matrix solver.
use std::cmp::{Ord,Ordering};
const SCALE:i64=20;
#[derive(Clone,Copy,Eq,PartialEq)]
struct Ratio(i64,i64);
impl Ratio{
 fn new(n:i64,d:i64)->Self{
    assert!(d>0&&n>=0);
    let (mut a,mut b)=(n,d);while b>0{(a,b)=(b,a%b);}
    Ratio(n/a,d/a)
 }
 fn output(&self)->String{format!("{} {}",self.0,self.1)}
}
impl Ord for Ratio{
 fn cmp(&self,other:&Self)->Ordering{
  (i128::from(self.0)*i128::from(other.1)).cmp(&(i128::from(self.1)*i128::from(other.0)))
 }
}
impl PartialOrd for Ratio{fn partial_cmp(&self,other:&Self)->Option<Ordering>{Some(self.cmp(other))}}

// Absolute sums of the three Lagrange coefficients at v, in common grid units.
fn three(a:i64,b:i64,c:i64,v:i64)->Ratio{
 assert!(a<b&&b<c&&c<v);
 let wa=(v-b)*(v-c)*(c-b);
 let wb=(v-a)*(v-c)*(c-a);
 let wc=(v-a)*(v-b)*(b-a);
 let d=(b-a)*(c-b)*(c-a);
 assert_eq!(wa-wb+wc,d);
 Ratio::new(wa+wb+wc,d)
}
fn chord(a:i64)->(i64,i64,i64){(180-a,180-a,4*a)}
fn radius(pts:&[(i64,i64,i64)],mask:usize)->Ratio{
 let(mut bd,mut ce)=(vec![],vec![]);
 assert_eq!(pts.len()-mask.count_ones()as usize,5);
 for (i,&(x,y,z)) in pts.iter().enumerate(){
    if mask&(1<<i)!=0{continue}
    assert_eq!(2*x+2*y+z,720);
    if x==y {assert_eq!(z%4,0);bd.push(z/4);}
    if x==6*y+2*z{assert_eq!(y%4,0);ce.push(y/4);}
 }
 bd.sort_unstable();bd.dedup();ce.sort_unstable();ce.dedup();
 if bd.len()>=3{
    // At most four readings on this line. Pick the cheapest triple.
    let mut result=Ratio::new(i64::MAX,1);
    for i in 0..bd.len(){for j in i+1..bd.len(){for k in j+1..bd.len(){
        result=result.min(three(bd[i],bd[j],bd[k],9*SCALE));
    }}}
    return result
 }
 if bd.len()==2&&ce.len()==3{
    let j=three(ce[0],ce[1],ce[2],6*SCALE);
    let (a,b)=(bd[0],bd[1]);
    let v=9*SCALE;
    let x=-15*SCALE;
    // Absolute weights with the common denominator (a-x)(b-x)(b-a).
    let wj=(v-a)*(v-b)*(b-a);
    let wa=(v-x)*(v-b)*(b-x);
    let wb=(v-x)*(v-a)*(a-x);
    let d=(a-x)*(b-x)*(b-a);
    assert_eq!(wj-wa+wb,d);
    return Ratio::new(wj*j.0+(wa+wb)*j.1,d*j.1)
 }
 Ratio(0,0)
}

fn thresholds(){
 // Check every denominator and every left numerator. For fixed i, the first
 // constraint imposes a lower limit on j. On that remaining interval the other
 // slack is concave. Start at its integer maximum and walk out to the first failure.
 for n in 1i64..=3395{
    let (mut meet,mut beat)=(0,0);
    for i in 1..n-1{
        let a=18*n*9*n+1153*i*i;
        let b=1153*i+18*n;
        let min_j=((a+b-1)/b).max(i+1);
        if min_j>=n{continue}
        let peak=min_j.max((n+i)/2);
        let slack=|j:i64|1153*(n-j)*(j-i)-16*n*(9*n-i);
        for offset in [-1,1]{
            let mut j=if offset<0{peak-1}else{peak};
            while j>=min_j&&j<n&&slack(j)>=0{
                let u=three(0,i,j,9*n);
                let v=three(i,j,n,9*n);
                let r=u.max(v);
                assert!(r.0<=1154*r.1);
                meet+=1;
                if r.0<1154*r.1{beat+=1}
                println!("3 {n} {i} {j} 0 {}",r.output());
                j+=offset
            }
        }
    }
    println!("2 {n} 0 0 0 {meet} {beat}");
 }
}
fn main(){
 let mut keep=vec![chord(0),chord(20),(288,0,144),(320,80,-80),(304,40,32)];
 for x in 35i64..=95{for y in -10i64..=50{
    let z=180-2*x-2*y;
    if (x-65).pow(2)+(y-20).pow(2)+(z-10).pow(2)>1125{continue}
    keep.push((4*x,4*y,4*z));
    for k in 0..6{
        println!("0 {x} {y} {k} 0 {}",radius(&keep,1<<k).output())
    }
    keep.pop();
 }}
 for i in 0..=20{for j in i..=20{
    keep.push(chord(i));keep.push(chord(j));
    for a in 0..7{for b in a+1..7{
        println!("1 {i} {j} {a} {b} {}",radius(&keep,(1<<a)|(1<<b)).output());
    }}
    keep.pop();keep.pop();
 }}
 thresholds();
}
