// Integer discriminant of Q(a,b)=n, one representative per turn orbit.
pub fn sector(n:usize)->Vec<(usize,usize)>{
    let mut row=vec![];let mut x=1;
    while x*x<=n{
        let r=4*n-3*x*x;
        let t=r.isqrt();
        if t*t==r&&t>=x&&(t-x)%2==0{row.push((x,(t-x)/2))}
        x+=1;
    }
    row
}
