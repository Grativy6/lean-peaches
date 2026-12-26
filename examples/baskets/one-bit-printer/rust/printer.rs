#![forbid(unsafe_code)]
//! Three deterministic printers for the same two-appearance promise.
//! A profile is the vector of bits that would print next on distinct words.
//! This is an experiment with 17 logical bits, not a measurement of RAM.
use std::io::{self, BufRead};

const N: usize = 17;
const SIZE: u32 = 1 << N;
const ALL: u32 = SIZE-1;

trait Printer: Default {
    fn profile(&self) -> u32;
    fn press(&mut self, i: usize);
}

#[derive(Default)]
struct Toggle(u32);
impl Printer for Toggle {
    fn profile(&self) -> u32 { self.0 }
    fn press(&mut self, i: usize) {
        assert!(i < N);
        self.0 ^= 1 << i;
    }
}

// The first bit need not be fixed in advance. New words get the parity of
// the number of previously seen words. Pending words retain a forced bit.
#[derive(Default)]
struct Shifting { seen: u32, forced: u32 }
impl Printer for Shifting {
    fn profile(&self) -> u32 {
        let start = if self.seen.count_ones() % 2 == 0 { 0 } else { ALL };
        (start & !self.seen) | self.forced
    }
    fn press(&mut self, i: usize) {
        assert!(i < N);
        let bit = 1 << i;
        if self.seen & bit == 0 {
            if self.profile() & bit == 0 { self.forced |= bit; }
            self.seen |= bit;
        }
    }
}

// Deliberately lossy control. The seventeenth key shares the first cell.
#[derive(Default)]
struct Folded(u16);
impl Printer for Folded {
    fn profile(&self) -> u32 {
        let n = self.0 as u32;
        n | ((n & 1) << 16)
    }
    fn press(&mut self, i: usize) {
        assert!(i < N);
        self.0 ^= 1 << (i%16);
    }
}

fn run<P: Printer>(xs: &[usize]) -> (Vec<u8>,u32) {
    let mut p=P::default();
    let mut tape=Vec::new();
    for &i in xs {
        assert!(i<N);
        tape.push(((p.profile() >> i)&1) as u8);
        p.press(i);
    }
    (tape,p.profile())
}

fn steer<P: Printer>(goal: u32) -> Result<usize,()> {
    let mut p=P::default();
    let mut used=0u32;
    for count in 0..=N {
        let missing=goal^p.profile();
        if missing==0 {return Ok(count)}
        if used & missing != 0 {return Err(())}
        let i=missing.trailing_zeros() as usize;
        used |= 1<<i;
        p.press(i);
    }
    Err(())
}

fn census<P:Printer>(label:&str) {
    let mut hist=[0u32;N+1];
    for target in 0..SIZE {
        hist[steer::<P>(target).expect("cannot reach a requested profile")]+=1;
    }
    assert_eq!(hist.iter().sum::<u32>(),SIZE);
    eprintln!("PASS {label} all {SIZE} targets. Steps 0..17: {hist:?}");
}

fn main() {
    census::<Toggle>("minimal");
    census::<Shifting>("shifting first bit");
    for i in 0..N {assert_eq!(run::<Folded>(&[i,i]).0,[0,1]);}
    let mut misses=0;
    for i in 0..N {
        for j in 0..N {
            if i==j {continue}
            let a=run::<Folded>(&[i,j,i]).0;
            if a[0]==a[2] {misses+=1;assert_eq!(i+j,16);}
        }
    }
    assert_eq!(misses,2);
    assert_eq!(run::<Folded>(&[0,16,0]).0,[0,1,0]);
    eprintln!("CONTROL Folded passes all 17 immediate repeats, fails 2 of 272 interleavings. A Q A -> 0 1 0.");
    for line in io::stdin().lock().lines() {
        let xs:Vec<usize>=line.unwrap().split_whitespace().map(|x|x.parse().unwrap()).collect();
        let (marks,next)=run::<Toggle>(&xs);
        let (other,shift)=run::<Shifting>(&xs);
        let row=|v:Vec<u8>|v.into_iter().map(|x|x.to_string()).collect::<Vec<_>>().join("");
        println!("{} {} {} {}",row(marks),next,row(other),shift);
    }
}
