import FirstStable
noncomputable section
namespace Window.Addresses
open Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

/-- The cleared polynomial for observing a general count y. -/
def shiftedCount (k y : ℕ) := reports k - C ((k.factorial*y:ℕ):R)

def states (k b y : ℕ) := (range (2^(k.log2+b))).filter
  (fun n => ways n k ≡ y [MOD 2^b])

variable {k b y w n r i v a m t : ℕ} {s : Finset ℕ} {xs : List ℕ}

theorem shiftedCount_monic (big : 0<k) (y : ℕ) :
    (shiftedCount k y).Monic ∧ (shiftedCount k y).natDegree=k := by
  have less : (C ((k.factorial*y:ℕ):R)).natDegree<(reports k).natDegree := by
    rw [natDegree_C,(reports_monic k).2];exact big
  exact ⟨(reports_monic k).1.sub_of_left (degree_lt_degree less),
    (natDegree_sub_eq_left_of_natDegree_lt less).trans (reports_monic k).2⟩

theorem factorial_cancel (fact : HasDepth k.factorial w) (b : ℕ) (z : R) :
    (2:R)^(b+w) ∣ (k.factorial:R)*z ↔ (2:R)^b∣z := by
  obtain ⟨a,odd,e⟩ := depth_form fact
  rw [e,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,add_comm b w,pow_add,mul_assoc,
    mul_dvd_mul_iff_left (pow_ne_zero _ two_ne),mul_comm (a:R),(Block.One.ofOdd odd).cancel]

theorem pass_iff (fact : HasDepth k.factorial w) (b n y : ℕ) :
    Passes (shiftedCount k y) (b+w) n ↔ ways n k ≡ y [MOD 2^b] := by
  rw [Passes,shiftedCount,eval_sub,reports_at,eval_C,Nat.cast_mul,Nat.cast_mul,←mul_sub,
    factorial_cancel fact,cast_same]

theorem state_match (fact : HasDepth k.factorial w) (e : a+k.log2=w)
    (b y : ℕ) : states k b y = matchesAt (shiftedCount k y) (b+w-a) (b+w) := by
  ext n
  rw [states,mem_filter,mem_range,is_match,pass_iff fact,show b+w-a=k.log2+b by omega]

/-- Inferring the number of live readings needs only the short local checks. -/
structure Meter (k a w : ℕ) (s : Finset ℕ) : Prop where
  positive : 0 < k
  factorial : HasDepth k.factorial w
  spacing : a+k.log2=w
  size : s.card=k
  floor : ∀ i∈s, a≤rent s i
  tests : ∀ i∈s, 2^(rent s i+radius s i-w)∣ways i k

theorem Meter.present (H : Meter k a w s) : s.Nonempty :=
  card_pos.mp (H.size.symm ▸ H.positive : 0<s.card)

def stopAt (s : Finset ℕ) (w : ℕ) := threshold s-w

theorem Meter.valid (H : Meter k a w s) (hy : 2^(stopAt s w)∣y) :
    Record (shiftedCount k y) s (radius s) := by
  obtain ⟨p,h⟩ := shiftedCount_monic H.positive y
  refine ⟨p,h.trans H.size.symm,?_,fun _ _ => le_rfl⟩
  intro i hi
  have e := to_top hi
  have z := dvd_trans (Nat.pow_dvd_pow 2 (Nat.sub_le_sub_right e w)) hy
  have v := (pass_iff H.factorial _ i y).mpr
    ((Nat.modEq_zero_iff_dvd.mpr (H.tests i hi)).trans (Nat.modEq_zero_iff_dvd.mpr z).symm)
  exact dvd_trans (pow_dvd_pow _ (by omega : rent s i+radius s i≤rent s i+radius s i-w+w)) v

theorem Meter.exact_start (H : Meter k a w s) (hy : 2^(stopAt s w)∣y) (b : ℕ) :
    (states k b y).card=volume s a ↔ stopAt s w≤b := by
  have e := H.spacing
  rw [state_match H.factorial e,(H.valid hy).first H.present H.floor (by omega)]
  unfold stopAt;omega

theorem Meter.before (H : Meter k a w s) (hy : 2^(stopAt s w)∣y)
    (small : b<stopAt s w) : (states k b y).card < volume s a := by
  have e := H.spacing
  rw [state_match H.factorial e]
  exact (H.valid hy).before H.present H.floor (by omega) (by unfold stopAt at small;omega)

theorem Meter.eventual (H : Meter k a w s) (hy : 2^(stopAt s w)∣y)
    (high : stopAt s w≤b) (n : ℕ) :
    ways n k ≡ y [MOD 2^b] ↔ ∃ i∈s,
      answer (shiftedCount k y) s (radius s) (b+w) i n := by
  have f : threshold s ≤ b+w := by unfold stopAt at high;omega
  rw [←pass_iff H.factorial]
  exact (H.valid hy).complete H.present (fun _ hi => (to_top hi).trans f) n

end Window.Addresses
