//! Independent ordinary-step search from the target backward.
//! Compile with rustc --edition 2021 -O direct_column.rs.
//! The target is a u64. Thirty-five doublings fit in a u128.

use std::env;
use std::io::{self, Write};
use std::process::ExitCode;

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct Arrival {
    odd: u8,
    ticks: u8,
    start: u128,
}

fn incoming(target: u128, x: u128, ticks: u8, odd: u8, best: &mut Option<Arrival>) {
    // Multiples of three have no checkpoint among their predecessors.
    if x % 3 == 0 {
        return;
    }
    if x < target && x % 12 == 5 {
        let next = Arrival { odd, ticks, start: x };
        if best.is_none_or(|old| next < old) {
            *best = Some(next);
        }
    }
    // Reverse.clock_lt gives j < 3h for a direct visit. The
    // affine traversal used by the other control is unnecessary.
    if ticks == 35 || best.is_some_and(|old| odd >= old.odd) {
        return;
    }
    if odd < 12 && x % 6 == 4 {
        incoming(target, (x - 1) / 3, ticks + 1, odd + 1, best);
    }
    // Doubling alone can never end at an odd checkpoint.
    if odd < 12 {
        incoming(target, 2 * x, ticks + 1, odd, best);
    }
}

fn find(n: u64) -> Option<Arrival> {
    assert_eq!(n % 12, 5);
    let mut best = None;
    incoming(n.into(), n.into(), 0, 0, &mut best);
    if let Some(hit) = best {
        let (mut x, mut spent) = (hit.start, 0);
        for _ in 0..hit.ticks {
            x = if x % 2 == 0 { x / 2 } else { spent += 1; 3 * x + 1 };
        }
        assert_eq!((x, spent), (n.into(), hit.odd));
    }
    best
}

fn main() -> ExitCode {
    let args: Vec<_> = env::args().skip(1).collect();
    if let [flag] = &args[..] {
        if flag == "--cost-bytes" {
            // Deliberately requested binary control. Offset k encodes
            // target 5 + 12k. Zero means no hit through this budget.
            let bytes: Vec<u8> = (0..531441).map(|k|
                find(5 + 12*k).map_or(0, |hit| hit.odd)
            ).collect();
            return match io::stdout().lock().write_all(&bytes) {
                Ok(()) => ExitCode::SUCCESS,
                Err(e) => { eprintln!("{e}"); ExitCode::FAILURE }
            };
        }
    }
    let target = match &args[..] {
        [] => Some(137),
        [value] => value.parse::<u64>().ok().filter(|x| x%12 == 5),
        _ => None,
    };
    let Some(n) = target else {
        eprintln!("Supply a positive u64 target congruent to 5 modulo 12.");
        return ExitCode::from(2);
    };
    match find(n) {
        Some(a) => println!("{} reaches {} in {} ordinary steps using {} odd moves.", a.start, n, a.ticks, a.odd),
        None => println!("No smaller checkpoint reaches {n} within twelve odd moves. Higher costs remain open here."),
    }
    ExitCode::SUCCESS
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn two_at_137() {
        assert_eq!(find(137), Some(Arrival { start: 125, odd: 7, ticks: 18 }));
    }
    #[test]
    fn adjacent_prices() {
        assert_eq!(find(61373), None);
        assert_eq!(find(2187137), None);
        assert_eq!(find(4312901), Some(Arrival { start: 4254845, odd: 12, ticks: 31 }));
    }
    #[test]
    fn widened_target() {
        assert_eq!(find(6325167101), Some(Arrival { start: 6240032681, odd: 12, ticks: 31 }));
    }
    #[test]
    fn first_checkpoint() {
        assert_eq!(find(5), None);
    }
}
