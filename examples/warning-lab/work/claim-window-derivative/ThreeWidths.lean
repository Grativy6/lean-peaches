import SeedPrices
noncomputable section
namespace Window.Derivative
open scoped Classical
open Window.K Window.Roots Window.Settling Window.Missing Finset
variable {k p s c d L j : ℕ}

-- For every individual branch, a weighted second difference of label
-- counts detects the exact width at which it begins to duplicate.
theorem isolate (L e : ℕ) :
    2*2^(L-e)+2^(L+2-e) = 3*2^(L+1-e)+(if L+1=e then 1 else 0 : ℕ) := by
  have a := double_rule L e
  have b := double_rule (L+1) e
  rw [show L+1+1=L+2 by rfl] at b
  split_ifs at * <;> omega

theorem from_three (k d L j : ℕ) (a : L+1+j=fee k+d)
    (formula : ∀ t, L≤t → labelsAt k d t = ∑ z∈places k, 2^(t-radiusBits k d z)) :
    2*labelsAt k d L+labelsAt k d (L+2) =
      3*labelsAt k d (L+1)+priceIs k j := by
  rw [formula _ le_rfl,formula _ (by omega),formula _ (by omega),priceIs,
    card_filter,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro z _
  simp only [isolate,show L+1=radiusBits k d z ↔ height k z=j by unfold radiusBits;omega]

theorem three_general {q : ℕ} (cert : Safe k q) (deep : Deep k q d)
    (wide : q+1≤L) (a : L+1+j=fee k+d) :
    2*labelsAt k d L+labelsAt k d (L+2) =
      3*labelsAt k d (L+1)+priceIs k j :=
  from_three _ _ _ _ a fun _ le => count cert deep (wide.trans le) 0

theorem Ready.three (ok : Ready k p s c) (paid : c≤d) (large : p+s≤L)
    (a : L+1+j=fee k+d) :
    2*labelsAt k d L+labelsAt k d (L+2) =
      3*labelsAt k d (L+1)+priceIs k j :=
  from_three _ _ _ _ a fun _ le => ok.count paid (large.trans le) 0

-- Translate observation width along with the divisibility threshold.
theorem Ready.shift (ok : Ready k p s c) (paid : c≤d) (large : p+s≤L) (t : ℕ) :
    labelsAt k (d+t) (L+t)=labelsAt k d L := by
  rw [labelsAt,labelsAt,ok.count (by omega : c≤d+t) (by omega : p+s≤L+t),ok.count paid large]
  apply sum_congr rfl
  intro z r
  obtain ⟨_,v,st⟩ := ok.stable z r
  rw [local_length ok.cap ok.pos r st (v.trans paid),
    local_length ok.cap ok.pos r st (by omega : _ ≤ d+t)]
  congr 1
  omega

theorem Ready.start (ok : Ready k p s c) (paid : c≤d) :
    p+s≤last k d := by
  obtain ⟨z,h,e⟩ := peak_attained ok.pos
  rw [last,e]
  exact ok.wide paid h

-- Below the cheapest possible order no new branch can begin to split.
theorem doubles (hk : 0<k) (wide : k.log2+d≤L)
    (formula : ∀ t, L≤t → labelsAt k d t = ∑ z∈places k, 2^(t-radiusBits k d z)) :
    labelsAt k d (L+1)=2*labelsAt k d L := by
  rw [formula _ (by omega),formula _ le_rfl,mul_sum]
  apply sum_congr rfl
  intro z r
  have t := (minimum_test (cap k) hk r).1
  have le : radiusBits k d z≤L := by unfold radiusBits;omega
  rw [double_rule,ite_eq_right (not_lt.mpr le),add_zero]

end Window.Derivative
