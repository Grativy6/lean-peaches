//! The simulation asks one side at a time. A set membership transmits a 0.
fn send(log: &mut String, choice: u8, set: u8) -> bool {
    let bit = set & (1 << choice) == 0;
    log.push(if bit { '1' } else { '0' });
    bit
}

fn tree(a: u8, b: u8) -> (String, bool) {
    let mut log = String::new();
    let clear = if send(&mut log, a, 16) {
        if send(&mut log, b, 6) {
            if send(&mut log, a, 15) {
                if send(&mut log, b, 112) {
                    if send(&mut log, b, 9) {
                        false
                    } else {
                        if send(&mut log, b, 1) {
                            false
                        } else {
                            true
                        }
                    }
                } else {
                    false
                }
            } else {
                if send(&mut log, a, 6) {
                    if send(&mut log, b, 17) {
                        if send(&mut log, a, 1) {
                            false
                        } else {
                            true
                        }
                    } else {
                        true
                    }
                } else {
                    if send(&mut log, a, 2) {
                        if send(&mut log, b, 49) {
                            false
                        } else {
                            true
                        }
                    } else {
                        if send(&mut log, b, 81) {
                            false
                        } else {
                            true
                        }
                    }
                }
            }
        } else {
            if send(&mut log, b, 2) {
                if send(&mut log, a, 99) {
                    false
                } else {
                    if send(&mut log, a, 35) {
                        false
                    } else {
                        true
                    }
                }
            } else {
                if send(&mut log, a, 101) {
                    false
                } else {
                    if send(&mut log, a, 32) {
                        true
                    } else {
                        false
                    }
                }
            }
        }
    } else {
        if send(&mut log, b, 15) {
            false
        } else {
            true
        }
    };
    (log, clear)
}

// Independent depth computation on nonempty subsets of the eight lists.
// 99 represents impossibility. No path needs more than 14 proper splits.
// A complete rectangle can stop immediately when it is monochromatic
// and a clear leaf exceeds or meets the requested count.
fn depth_limit(floor: usize) -> u8 {
    let mut d = vec![[99u8; 256];256];
    for rows in 1usize..=255 {
        for cols in 1usize..=255 {
            let mut clear=0;
            let total=rows.count_ones() as usize * cols.count_ones() as usize;
            for a in 0..8 {
                for b in 0..8 {
                    if (rows>>a)&1 != 0 && (cols>>b)&1 != 0 && (a&b)==0 {clear+=1;}
                }
            }
            let mut best=99u8;
            if clear==0 || clear==total && clear>=floor {
                best=0;
            } else if clear>=floor {
                let mut s=(rows-1)&rows;
                while s!=0 {
                    best=best.min(1+d[s][cols].max(d[rows^s][cols]));
                    s=(s-1)&rows;
                }
                let mut u=(cols-1)&cols;
                while u!=0 {
                    best=best.min(1+d[rows][u].max(d[rows][cols^u]));
                    u=(u-1)&cols;
                }
            }
            d[rows][cols]=best;
        }
    }
    d[255][255]
}

fn main() {
    for floor in 1..=4 {println!("floor {floor} {}",depth_limit(floor));}
    for a in 0..8 {
        for b in 0..8 {
            let (trace,clear)=tree(a,b);
            println!("{a} {b} {trace} {}",u8::from(clear));
        }
    }
}
