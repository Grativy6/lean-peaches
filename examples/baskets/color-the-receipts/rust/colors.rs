//! Count pinned proper colorings by assigning only the even vertices.
//! Every odd vertex is then independent. A conflict gives zero choices.
fn visit(even:&[usize],allowed:[u8;16],pos:usize,n:usize)->u64{
    if pos==even.len() {
        return allowed[..even.len()].iter().map(|mask|u64::from(mask.count_ones())).product();
    }
    let place=even[pos];
    let colors=if place==0 {1}else{3};
    let mut tally=0;
    'try_color: for v in 0..colors {
        let mut next=allowed;
        for i in 0..n {
            // Each adjacent integer pair has exactly one odd-popcount member.
            let neighbor=(place^(1<<i))>>1;
            next[neighbor]&=!(1<<v);
            if next[neighbor]==0 {continue 'try_color}
        }
        tally+=visit(even,next,pos+1,n);
    }
    tally
}

fn count(n:usize)->u64{
    if n==0 {return 1;}
    let even:Vec<usize>=(0usize..1<<n).filter(|x|x.count_ones()%2==0).collect();
    visit(&even,[7;16],0,n)
}

fn main(){
    for n in 0..=5 {println!("{n} {}",count(n));}
}
