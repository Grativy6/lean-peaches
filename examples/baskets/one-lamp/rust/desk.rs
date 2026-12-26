//! Inspect a register image. The rightmost bit is key A.
//! Input lines are decimal n, old field, spent field, lamp.
//! An OK image can still be either endpoint, or outside the model.
use std::io::{self, BufRead};

fn inspect(n: u32, old: u32, spent: u32, lamp: u32) -> &'static str {
    if n > 31 || (old | spent) >> n != 0 || lamp > 1 {
        return "bad-input";
    }
    if old & spent != 0 {
        return "hold-cell";
    }
    if (old | spent).count_ones() % 2 != lamp {
        return "hold-lamp";
    }
    "consistent"
}

fn main() -> io::Result<()> {
    for line in io::stdin().lock().lines() {
        let fields: Result<Vec<u32>, _> = line?.split_ascii_whitespace().map(str::parse).collect();
        let answer = match fields.as_deref() {
            Ok(&[n, old, spent, lamp]) => inspect(n, old, spent, lamp),
            _ => "bad-input",
        };
        println!("{answer}");
    }
    Ok(())
}
