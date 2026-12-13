//! Independent ordinary Collatz clocks. Compile with
//! rustc --edition 2021 -O moving_cut.rs

use std::env;
use std::io::{self, Write};
use std::process::ExitCode;

#[derive(Debug)]
struct Visit {
    guest: u128,
    ticks: u8,
    odds: u8,
}

fn forward(n: u128) -> u128 {
    if n % 2 == 0 { n / 2 } else { 3 * n + 1 }
}

// In this three-step window the visitor spends at most 13 odd
// updates. The bound j < i + 3*odd allows at most 41 ticks.
// A u64 start leaves room for all 41 inverse doublings in u128.
fn back(n: u128, x: u128, used: u8, ticks: u8, left: u8, end: u8) -> Option<Visit> {
    if ticks >= end || x % 3 == 0 {
        return None;
    }
    // The remaining odds have at least one intervening halving
    // per adjacent pair. A value this high is unreachable.
    if x << left >= 2 * n * 3u128.pow(left.into()) {
        return None;
    }
    if x < n && x % 12 == 5 {
        return Some(Visit { guest: x, ticks, odds: used });
    }
    if left == 0 {
        return None;
    }
    if x % 6 == 4 {
        if let Some(ans) = back(n, x / 3, used + 1, ticks + 1, left - 1, end) {
            return Some(ans);
        }
    }
    back(n, 2 * x, used, ticks + 1, left, end)
}

fn first(target: u64) -> Option<(u8, Visit, u128)> {
    assert_eq!(target % 12, 5);
    let n = target as u128;
    let mut y = n;
    let mut budget = 12u8;
    for i in 0..=3 {
        if let Some(ans) = back(n, y, 0, 0, budget, i + 3 * budget) {
            let mut x = ans.guest;
            let mut fee = 0;
            for _ in 0..ans.ticks {
                fee += (x % 2) as u8;
                x = forward(x);
            }
            assert!(ans.guest < n && ans.guest % 12 == 5);
            assert_eq!((x, fee), (y, ans.odds));
            assert!(fee <= budget);
            return Some((i, ans, y));
        }
        budget += (y % 2) as u8;
        y = forward(y);
    }
    None
}

fn code(n: u64) -> u8 {
    first(n).map_or(4, |answer| answer.0)
}

fn main() -> ExitCode {
    let args: Vec<_> = env::args().skip(1).collect();
    if let [flag] = &args[..] {
        if flag == "--tick-bytes" {
            // Offset q represents n=5+12q. Four encodes absence
            // through step three. Output is binary only on request.
            let result: Vec<_> = (0..2 * 531441).map(|q| code(5 + 12*q)).collect();
            return match io::stdout().lock().write_all(&result) {
                Ok(()) => ExitCode::SUCCESS,
                Err(e) => { eprintln!("{e}"); ExitCode::FAILURE }
            };
        }
    }
    let target = match &args[..] {
        [] => Some(6653),
        [arg] => arg.parse::<u64>().ok().filter(|x| x % 12 == 5),
        _ => None,
    };
    let Some(n) = target else {
        eprintln!("Supply one u64 target congruent to 5 modulo 12.");
        return ExitCode::from(2);
    };
    match first(n) {
        Some((i,v,y)) => println!(
            "First target tick {i}. {n} reaches {y}. Visitor {} reaches it at tick {} using {} odds.",
            v.guest, v.ticks, v.odds),
        None => println!("No meeting through tick 3 with twelve extra odds. Later ticks are open here."),
    }
    ExitCode::SUCCESS
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn unchanged_target() { assert_eq!(code(137), 0); }
    #[test]
    fn one_tick() { assert_eq!(code(802697), 1); }
    #[test]
    fn same_trits() {
        assert_eq!(code(6653), 3);
        assert_eq!(code(19138529), 4);
        assert_eq!(19138529 % 3u64.pow(14), 6653);
    }
    #[test]
    fn first_checkpoint() { assert_eq!(code(5), 4); }
}
