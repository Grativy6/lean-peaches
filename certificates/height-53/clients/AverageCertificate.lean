import clients.GroupTail
import clients.PairDemand

/-! Retain the same two signed rows and finite count. Replace the
uniform maximum in the tail by a verified average over short periods. -/
noncomputable section
namespace CleanPeaches.PeriodTail
open Finset SecondRow Filter PeriodGroups HeightClient
open scoped Topology

theorem certify (z : Pair) {a T price : ℝ} {N : ℕ} (big : 1 ≤ a) (stop : a^2 ≤ N)
    (upper : ∀ n ≥ N, total z.P z.Q a n ≤ price) (nn : 0 ≤ price)
    (paid : (T^2+4)*price < 2*Real.log a - 1/48) : UpTo T := by
  apply HeightCertificate.upTo_of_right
  intro s high height zero
  have small : s.re < 1 := lt_of_not_ge fun h ↦ riemannZeta_ne_zero_of_one_le_re h zero
  have grow : Tendsto (fun n : ℕ ↦ (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ show (n:ℝ) ≤ n+1 by simp) tendsto_natCast_atTop_atTop
  have tail := (tendsto_const_nhds (x:=((z.B+2*z.C)/a))).div_atTop grow
  have lim := ((tendsto_const_nhds (x:=price)).add tail).const_mul ‖s*(s+1)‖
  rw [add_zero] at lim
  have cap : 2*Real.log a - 1/48 ≤ ‖s*(s+1)‖ * price := by
    apply ge_of_tendsto lim
    filter_upwards [eventually_ge_atTop N] with n late
    have h := z.demand big (stop.trans (Nat.cast_le.mpr late)) high zero
    exact h.trans (mul_le_mul_of_nonneg_left (add_le_add_left (upper _ late) _) (norm_nonneg _))
  exact paid.not_ge (cap.trans (mul_le_mul_of_nonneg_right
    (HeightCertificate.product high small height) nn))

def mean (p q : Plan) (D : ℕ) : ℚ := (limit p:ℚ)/D + 2*((limit q:ℚ)/D)

def chargeQ (p q : Plan) (D a scale N units R : ℕ) : ℚ :=
  let x := mean p q D / a
  (units:ℚ)/scale + (x/(N+1) + (R*x)*(1/((N+1:ℚ)*(N+2))))

theorem bound {x : Lists} (ok : x.ready) {a scale N units R : ℕ} {p q : Plan}
    (bp : Fits R p x.base.positive x.base.negative x.base.den)
    (bq : Fits R q x.pos x.neg 0)
    (ap : 0 < a) (sp : 0 < scale) (stop : a^2 ≤ N)
    (cnt : x.block a scale 0 N ≤ units) :
    ∃ z : Pair, ∀ n ≥ N, total z.P z.Q a n ≤ (chargeQ p q x.base.den a scale N units R:ℝ) := by
  have allow (m : ℕ) : (∑ i ∈ range m,
      (|(x.base.running (N+1+i):ℝ)| + 2 * |(x.correction (N+1+i):ℝ)|)) ≤
        ((m:ℝ)+R)*(mean p q x.base.den:ℝ) := by
    have hp := enclose bp (N+1) m x.base.den
    have hq := enclose bq (N+1) m x.base.den
    simp only [PeriodGroups.running,Nat.zero_add] at hq
    change (∑ i ∈ range m, |(x.correction (N+1+i):ℝ)|) ≤ _ at hq
    change (∑ i ∈ range m, |(x.base.running (N+1+i):ℝ)|) ≤ _ at hp
    rw [sum_add_distrib,←mul_sum,mean]
    push_cast
    linarith only [hp,hq]
  obtain ⟨z,hp,hq,_,_⟩ := Lists.witness ok
  refine ⟨z,fun n late ↦ ?_⟩
  rw [hp,hq]
  apply (cost (by exact_mod_cast ap : (0:ℝ) < a) (by exact_mod_cast stop : (a:ℝ)^2 ≤ N)
    (by unfold mean;positivity) allow late).trans
  apply (add_le_add_left (Lists.charge_le ok ap sp cnt) _).trans_eq
  rw [credit,fee,chargeQ]
  push_cast
  rw [show (N:ℝ)+1+1 = N+2 by ring]

theorem lower : (229:ℝ)/50 ≤ 2*Real.log 10 - 1/48 := by
  rw [show (10:ℝ) = 2*5 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  linarith only [Real.log_five_gt_d9,Real.log_two_gt_d9]

end CleanPeaches.PeriodTail
