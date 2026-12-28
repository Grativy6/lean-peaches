// Find the largest hidden target at the 64 corners of the six reading intervals.
// The six cardinal forms are given in the monomial order xx,yy,zz,xy,xz,yz,
// multiplied by 162. All coordinates are in twentieths.
const FORMS:[[i64;6];6]=[
 [8,112,64,-120,-48,16],
 [0,64,0,-32,0,-64],
 [0,75,100,-75,-25,-25],
 [0,-27,0,27,0,81],
 [0,-54,0,54,0,0],
 [0,-162,-162,162,81,0]
];
const SCALE:i64=162*20*20;
fn values(x:i64,y:i64,z:i64)->[i64;6]{
    let v=[x*x,y*y,z*z,x*y,x*z,y*z];
    FORMS.map(|row| row.iter().zip(v).map(|(c,k)|c*k).sum())
}
fn reduce(mut a:i64,mut b:i64)->i64{
    while b!=0{(a,b)=(b,a%b)}
    a
}
fn main(){
    for(i,(x,y,z))in [(90,0,0),(45,45,0),(72,0,36),(40,40,20),(80,20,-20),(80,0,20)].into_iter().enumerate(){
        for(j,a)in values(x,y,z).into_iter().enumerate(){
            assert_eq!(a,if i==j{SCALE}else{0})
        }
    }
    let v=values(0,0,180).map(|a|{assert_eq!(a%SCALE,0);a/SCALE});
    // Use the radius and centre, independently of the test against H.
    for x in 35..=95{
        for y in -10..=50{
            let z=180-2*(x+y);
            let norm=i64::pow(x-65,2)+i64::pow(y-20,2)+i64::pow(z-10,2);
            if norm>1125{continue}
            let e=values(x,y,z);
            let den=e[5];
            if norm==1125{
                assert_eq!(den,0);assert_ne!(v[5],0);
                println!("{x} {y} {z} 0 0 0 0");continue
            }
            assert!(den>0);
            let mut high=i64::MIN;
            let(mut pos,mut neg,mut count)=(0i32,0i32,0u32);
            for mask in 0..64 {
                let sign=|i:usize|if mask&(1<<i)!=0{1i64}else{-1};
                // Values at the first five points are the chosen signs.
                // Solve the one remaining constraint for the value at W.
                let unscaled_w=SCALE*sign(5)-(0..5).map(|i|e[i]*sign(i)).sum::<i64>();
                let target=v[5]*unscaled_w+den*(0..5).map(|i|v[i]*sign(i)).sum::<i64>();
                if target>high {high=target;pos=mask;neg=63^mask;count=1}
                else if target==high {pos&=mask;neg&=63^mask;count+=1}
            }
            assert!(high>0);
            assert_eq!(count,1u32<<(6-(pos|neg).count_ones()));
            let unit=reduce(high,den);
            println!("{x} {y} {z} {} {} {pos} {neg}", high/unit,den/unit);
        }
    }
}
