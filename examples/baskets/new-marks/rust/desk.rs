//! Check whole-field and lamp formats. No writes, records or I/O beyond standard streams.
//! Form "C n old code" or "L n old code", width at most 17.
//! Key A is the low bit of old. Human output is A-first counts, or - on an empty desk.
use std::io::{self, BufRead};

fn decode(kind: &str, n: u32, old: u32, mark: u32) -> Option<String> {
    if n > 17 || old >= 1 << n || mark >= 2 << n {
        return None;
    }
    let high = mark >> n;
    let low = mark % (1 << n);
    let spent = match kind {
        "C" => {
            if old.count_ones() % 2 != high { return None; }
            let mut input = low;
            let mut bits = 0;
            for i in 0..n {
                if old & (1 << i) == 0 {
                    bits |= (input & 1) << i;
                    input >>= 1;
                }
            }
            if input != 0 { return None; }
            bits
        }
        "L" => {
            if low & old != 0 || (old | low).count_ones() % 2 != high { return None; }
            low
        }
        _ => return None,
    };
    let mut out = String::new();
    for i in 0..n {
        out.push(if old & (1 << i) != 0 { '1' }
                 else if spent & (1 << i) != 0 { '2' }
                 else { '0' });
    }
    if n == 0 { out.push('-'); }
    Some(out)
}

fn request(line: &str) -> Option<String> {
    let mut words = line.split_ascii_whitespace();
    let kind = words.next()?;
    let n = words.next()?.parse().ok()?;
    let old = words.next()?.parse().ok()?;
    let mark = words.next()?.parse().ok()?;
    if words.next().is_some() { return None; }
    decode(kind, n, old, mark)
}

fn main() -> io::Result<()> {
    for line in io::stdin().lock().lines() {
        match request(&line?) {
            Some(s) => println!("{s}"),
            None => println!("hold"),
        }
    }
    Ok(())
}
