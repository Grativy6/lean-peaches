// Estimate once in fixed point, then check both strict radical endpoints.
// The largest ordinary argument here is 600,070,000.
pub fn closest(n:i128)->i128{
    if n==0{return 0}
    let a=(6708203932499369089*n+500000000000000000)/1000000000000000000;
    let rhs=180*n*n;
    assert!((2*a-1).pow(2)<rhs && rhs<(2*a+1).pow(2));
    a
}
pub fn dial(n:usize,m:usize)->(u8,i16){
    let k=n as i128;let scale=m as i128;
    let a=closest(k);
    ((9*k-a).rem_euclid(6)as u8,i16::try_from(scale*a-closest(k*scale)).unwrap())
}
