//! Divide by a certified floor of the coefficient orders first.
//! The next 128 bits are in a wrapping unsigned ring; the absolute
//! cutoff at 224 discards only j >= 224. Exhaustion is an error.
fn inv(x: u128) -> u128 {
    assert_eq!(x & 1, 1);
    let mut v = 1u128;
    for _ in 0..7 {
        v = v.wrapping_mul(2u128.wrapping_sub(v.wrapping_mul(x)));
    }
    v
}
const END: u32 = 224;
pub struct Lens(Vec<(u32, u128)>);
impl Lens {
    pub fn new(k: u128) -> Self {
        let mut weights = vec![(0, 1u128)];
        let mut odd = 1u128;
        let mut cost = 0;
        for j in 1..=k.min(END as u128 - 1) {
            let t = k - j + 1;
            let (r, s) = (t.trailing_zeros(), j.trailing_zeros());
            cost = cost + 1 + r - s;
            odd = odd
                .wrapping_neg()
                .wrapping_mul(t >> r)
                .wrapping_mul(inv(j >> s));
            weights.push((cost, odd));
        }
        Self(weights)
    }
    pub fn reading(&self, a: u128, d: u32) -> u128 {
        assert!(d < 120 && a < 1 << d);
        if a == 0 {
            return 0;
        }
        let mut min = if a < self.0.len() as u128 {
            self.0[a as usize].0.min(END)
        } else {
            END
        };
        // Collect exterior fractions by cost. A sign common to one
        // power does not affect its order.
        let mut terms = Vec::new();
        let mut floor = min;
        for (j, &(p, u)) in self.0.iter().enumerate() {
            if j as u32 >= min {
                break;
            }
            let z = a.abs_diff(j as u128);
            let r = z.trailing_zeros();
            if r >= d || p + d - r >= END {
                continue;
            }
            let step = d - r;
            let inv_unit = if a > j as u128 {
                inv(z >> r)
            } else {
                inv(z >> r).wrapping_neg()
            };
            terms.push((p + step, step, u, inv_unit));
            floor = floor.min(p + step);
        }
        let cap = (floor + 128).min(END);
        min = min.min(cap);
        let mut ans = 0;
        for e in 1..=cap {
            let mut sum = 0u128;
            let mut more = false;
            for &mut (ref mut v, step, ref mut u, x) in &mut terms {
                if *v > min || *v >= cap {
                    continue;
                }
                *u = u.wrapping_mul(x);
                sum = sum.wrapping_add(*u << (*v - floor));
                *v += step;
                more |= *v <= min;
            }
            let price = floor + sum.trailing_zeros();
            if price < cap && price <= min {
                min = price;
                ans = e as u128;
            }
            if !more {
                break;
            }
        }
        assert!(min < cap, "inconclusive at {a} depth {d}");
        ans
    }
    pub fn split(&self, a: u128, d: u32) -> [u128; 4] {
        let s = self.reading(a, d);
        let l = self.reading(a, d + 1);
        let r = self.reading(a + (1 << d), d + 1);
        [s, l, r, s + 1 - l - r]
    }
}
