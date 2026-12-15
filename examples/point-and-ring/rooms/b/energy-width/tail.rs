//! Numerical stress test only. Generate the Laguerre coefficients by
//! a scaled three-term recurrence, without polynomial vectors or factorials.
fn main() {
    let r: f64=730736.731;
    let a=1_999_966.0/(r*r);
    let first=1_999_965;
    for t in (3..=23).step_by(2) {
        let h=2.0*a*(t as f64);
        let x=2.0*a*r*r/(1.0-h*h);
        let b=(1.0-h)/(1.0+h);
        let base=2.0*a*r/(1.0+h).powi(2);
        let mut scale: i64=0;
        let mut p=1.0_f64;
        let mut prev=0.0;
        let mut full=0.0;
        let mut tail=0.0;
        let mut tail2=0.0;
        for j in 0..first+500_000 {
            let n=(j+1) as f64;
            if j>=900_000 {
                let u=(scale as f64)*std::f64::consts::LN_2-a*r*r/(1.0+h);
                let coeff=base*(u+p.abs().ln()).exp()/n.sqrt();
                full+=coeff*coeff;
                if j>=first {tail+=coeff*coeff;}
                if j>=first+250_000 {tail2+=coeff*coeff;}
            }
            let next=b*(2.0-x/n)*p-b*b*prev;
            prev=p;
            p=next;
            if p.abs().max(prev.abs())>2.0_f64.powi(240) {
                p*=2.0_f64.powi(-200);
                prev*=2.0_f64.powi(-200);
                scale+=200;
            }
        }
        let ratio=full*r*2.0*(4.0*std::f64::consts::PI*(t as f64)).sqrt();
        let sampled=tail.sqrt();
        assert!((ratio-1.0).abs()<1.0e-7);
        assert!(tail2 < tail*1.0e-6);
        assert!(sampled<if t==3 {1.0e-20}else{7.0e-28});
        println!("t {t:2} sampled norm ratio squared {ratio:.10}, tail {sampled:.6e}, last-half share {:.3e}",tail2/tail);
    }
}
