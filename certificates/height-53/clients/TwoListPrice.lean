import clients.Correction

/-! Every rounding direction is proved over the reals. Only integer
operations on the four lists occur in the executable block sums. -/
noncomputable section
namespace CleanPeaches.SecondRow.Lists
open ListRow AbelCounter FiniteRadius

theorem bend_upper (a k : ℕ) :
    100 * ((a:ℝ)^2+k+2-2*a*Real.sqrt k) ≤ (bend a k:ℝ) := by
  let h := (10000*k).sqrt
  have up : (h:ℝ) ≤ 100 * Real.sqrt k := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity),show (100:ℝ)^2 = 10000 by norm_num]
    exact_mod_cast Nat.sqrt_le' (10000*k)
  have nat : 100*(a^2+k+2) ≤ bend a k + 2*a*h := by unfold bend h;omega
  have real := Nat.cast_le (α:=ℝ) |>.mpr nat
  push_cast at real
  linarith only [real,mul_le_mul_of_nonneg_left up (Nat.cast_nonneg (α:=ℝ) a)]

theorem numerator_upper (a k pp pn qp qn : ℕ) :
    100 * feeTop a ((pp:ℝ)-pn) ((qp:ℝ)-qn) k ≤ (numerator a k pp pn qp qn:ℝ) := by
  have h := gap_eq (a^2*(pp+qp)+(k+1)*(pn+qp)) (a^2*(pn+qn)+(k+1)*(pp+qn))
  have j := gap_eq (pp+qn) (pn+qp)
  push_cast at h j
  rw [feeTop,numerator,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,
    ← h,← j,← gap_eq qp qn,Nat.cast_ofNat]
  have first : ((a:ℝ)^2-(k+1))*((pp:ℝ)-pn)+((a:ℝ)^2+(k+1))*((qp:ℝ)-qn) =
      ((a:ℝ)^2*(pp+qp)+(k+1)*(pn+qp))-((a:ℝ)^2*(pn+qn)+(k+1)*(pp+qn)) := by ring
  have second : ((pp:ℝ)-pn)-((qp:ℝ)-qn) = ((pp:ℝ)+qn)-(pn+qp) := by ring
  rw [first,second,mul_add]
  exact add_le_add_right (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (bend_upper a k) (abs_nonneg _)) _

theorem scale_out {d : ℝ} (dp : 0 < d) (p q a k : ℝ) :
    d * feeTop a (p/d) (q/d) k = feeTop a p q k := by
  unfold feeTop
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,← sub_div,abs_div,abs_div,abs_div,
    abs_of_pos dp]
  field_simp

theorem tick_upper {x : Lists} (ok : x.ready) {a k : ℕ} (ap : 0 < a) (kp : 0 < k)
    (scale : ℕ) : (scale:ℝ) * priceAt a (x.base.running k) (x.correction k) k ≤
      (x.tick a scale k:ℝ) := by
  have dp := ok.1.2.2.1
  have d : 0 < (x.base.den:ℝ) := by exact_mod_cast dp
  have top : 100 * ((x.base.den:ℝ) * feeTop a (x.base.running k) (x.correction k) k)
      ≤ (x.charge a k:ℝ) := by
    unfold Data.running correction primitive charge
    push_cast
    rw [scale_out d]
    exact numerator_upper ..
  have h : scale * x.charge a k ≤ 100*x.base.den*a*k*(k+1)*(k+2)*x.tick a scale k :=
    (Nat.lt_mul_div_succ _ (by positivity : 0 < 100*x.base.den*a*k*(k+1)*(k+2))).le
  have j := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at j
  unfold priceAt
  field_simp
  apply le_of_mul_le_mul_left _ d
  linarith only [j,mul_le_mul_of_nonneg_left top (Nat.cast_nonneg (α:=ℝ) scale)]

theorem block_total (x : Lists) (a scale n : ℕ) :
    x.block a scale 0 n = ∑ i ∈ Finset.range n, x.tick a scale (i+1) := by
  induction n with
  | zero => simp [block]
  | succ n ih => rw [block,ih,Finset.sum_range_succ,zero_add]

theorem charge_le {x : Lists} (ok : x.ready) {a scale n t : ℕ} (ap : 0 < a) (sp : 0 < scale)
    (eq : x.block a scale 0 n ≤ t) : total x.base.running x.correction a n ≤ (t:ℝ)/scale := by
  rw [le_div_iff₀' (by positivity)]
  refine le_trans ?_ (Nat.cast_le.mpr eq)
  rw [block_total,Nat.cast_sum,total,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simpa only [Nat.cast_add_one] using tick_upper ok ap (Nat.succ_pos i) scale

def priceQ (x : Lists) (a scale n t : ℕ) : ℚ :=
  (t:ℚ)/scale + (((x.base.ceiling:ℚ)/x.base.den + 2*(x.capQ/x.base.den:ℚ))/a)/(n+1)

theorem pay {x : Lists} (ok : x.ready) {a scale n t : ℕ} (ap : 0 < a) (sp : 0 < scale)
    (eq : x.block a scale 0 n ≤ t) : ∃ z : Pair, fullPrice z a n ≤ (x.priceQ a scale n t:ℝ) := by
  obtain ⟨z,hp,hq,hb,hc⟩ := witness ok
  refine ⟨z,?_⟩
  rw [fullPrice,priceQ,hp,hq,hb,hc]
  push_cast
  exact add_le_add_left (charge_le ok ap sp eq) _

end CleanPeaches.SecondRow.Lists
