//! Local series at an integer centre, computed modulo 2^64.
//! Multiplications in this ring use wrapping arithmetic deliberately.
fn inverse(a: u64) -> u64 {
    assert_eq!(a & 1, 1);
    let mut x = 1u64;
    for _ in 0..6 {
        x = x.wrapping_mul(2u64.wrapping_sub(x.wrapping_mul(a)));
    }
    x
}

pub struct Series([u64; 64]);
impl Series {
    pub fn new(k: u64) -> Self {
        let mut w = [0u64; 64];
        w[0] = 1;
        let mut unit = 1u64;
        let mut val = 0;
        for j in 1..=k.min(63) {
            let t = k + 1 - j;
            let (x, y) = (t.trailing_zeros(), j.trailing_zeros());
            val = val + x - y;
            unit = unit
                .wrapping_mul(t >> x)
                .wrapping_mul(inverse(j >> y))
                .wrapping_neg();
            w[j as usize] = unit.checked_shl(val + j as u32).unwrap_or(0);
        }
        Self(w)
    }
    pub fn index(&self, a: u64, d: u32) -> u64 {
        assert!(d < 64 && a < 1 << d);
        let mut best = if a < 64 {
            self.0[a as usize].trailing_zeros()
        } else {
            64
        };
        let mut last = 0;
        // First powers add all outside poles. Higher powers can be
        // skipped as soon as even a single term cannot reach the minimum.
        let mut level = 1;
        while level <= best {
            let mut coeff = 0u64;
            let mut later = false;
            for j in 0..=(best - level).min(63) {
                if j + level > coeff.trailing_zeros() {
                    break;
                }
                let x = a.wrapping_sub(j as u64);
                let r = x.trailing_zeros();
                if r >= d {
                    continue;
                }
                let cost = self.0[j as usize].trailing_zeros();
                let shift = (d - r) * level;
                if cost + shift > best {
                    continue;
                }
                later |= cost + shift + d - r <= best;
                if cost + shift < 64 {
                    let f = inverse(x >> r).wrapping_pow(level);
                    coeff = coeff.wrapping_add((self.0[j as usize] << shift).wrapping_mul(f));
                }
            }
            let price = coeff.trailing_zeros();
            if price <= best && price < 64 {
                best = price;
                last = level as u64;
            }
            if !later {
                break;
            }
            level += 1;
        }
        assert!(best < 64, "unresolved series at {a}, {d}");
        last
    }
    pub fn cut(&self, a: u64, d: u32) -> [u64; 4] {
        let p = self.index(a, d);
        let l = self.index(a, d + 1);
        let r = self.index(a + (1 << d), d + 1);
        [p, l, r, p + 1 - l - r]
    }
    pub fn gap(&self, k: u64) -> u64 {
        let mut stack = vec![(0u64, 0u32, k)];
        let mut count = 0;
        while let Some((a, d, m)) = stack.pop() {
            if m <= 1 {
                count += m;
                continue;
            }
            for t in [a, a + (1 << d)] {
                let samples = if t > k { 0 } else { 1 + ((k - t) >> (d + 1)) };
                stack.push((t, d + 1, (samples + self.index(t, d + 1)) - 1));
            }
        }
        k - count
    }
}
