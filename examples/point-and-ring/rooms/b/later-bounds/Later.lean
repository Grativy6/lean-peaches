import OneTotal
import PriceAfter
import Mathlib.Data.Nat.Find

/-! Computing the exact future answers of a named rule requires the cap
and the update policy. When the bounds refer to the same measurements,
both remain valid and we may take their coordinatewise minimum. -/
namespace RingLab.Later
open RingLab.Allowance RingLab.OneTotal CleanPeaches.CorpusReceipt
open RingLab.Mixture hiding bill
open RingLab.Gauge RingLab.Band

def threshold (cap : Option ℕ) :=
  Nat.findGreatest (fun b => accept b cap = true) 400

theorem basic (n b : ℕ) :
    accept b (some n) = true ↔ b ≤ 400 ∧
      (n+1)*(21747000*b) ≤ (995499 - 150*b)^2 := by
  simp [accept,covers,fits,bill,Allowance.price,free]

theorem threshold_iff (cap : Option ℕ) (b : ℕ) :
    accept b cap = true ↔ b ≤ threshold cap := by
  have start : accept 0 cap = true := by
    cases cap with
    | none => decide
    | some n => simp [basic]
  have ok : accept (threshold cap) cap = true :=
    Nat.findGreatest_spec (P:=fun b => accept b cap = true) (by decide : 0 ≤ 400) start
  constructor
  · intro h
    apply Nat.le_findGreatest _ h
    cases cap with
    | none => simp [accept,covers,bill] at h; omega
    | some n => exact ((basic n _).mp h).1
  · intro h
    cases cap with
    | none =>
      have eq : threshold none = 0 := by simpa [accept,covers,bill] using ok
      rw [show b=0 by omega]
      exact start
    | some n =>
      obtain ⟨lim,pay⟩ := (basic n _).mp ok
      rw [basic]
      refine ⟨h.trans lim,?_⟩
      exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)).trans
        (pay.trans (Nat.pow_le_pow_left (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ h) _) 2))

theorem observed (cap : Option ℕ) (b d u v : ℕ) :
    accept (value b d u v) cap = true ↔ answer b (threshold cap) d u v :=
  threshold_iff _ _

theorem update_sound {F : World} {p d u v : ℕ} {cap : Option ℕ}
    (pressure : reading 1 F ≤ (1+(p:ℝ)/1000000)/256)
    (turn : (1-(d:ℝ)/1000000)/16 ≤ record 1 3 F)
    (freshPressure : reading 1 F ≤ (1+(u:ℝ)/1000000)/256)
    (freshTurn : (1-(v:ℝ)/1000000)/16 ≤ record 1 3 F)
    (source : supplied F cap)
    (yes : answer (bill p d) (threshold cap) d u v) : Located F := by
  have ok := (observed _ _ _ _ _).mpr yes
  simp only [value,bill,Nat.add_sub_cancel] at ok
  apply sound_total (p:=min p u) (d:=min d v) (cap:=cap) _ _ source ok
  · rcases le_total p u with h|h
    · rw [min_eq_left h]; exact pressure
    · rw [min_eq_right h]; exact freshPressure
  · rcases le_total d v with h|h
    · rw [min_eq_left h]; exact turn
    · rw [min_eq_right h]; exact freshTurn

theorem cutoff_at {n t : ℕ} (yes : accept t (some n) = true)
    (no : accept (t+1) (some n) = false) : threshold (some n) = t := by
  rw [← Bool.not_eq_true,threshold_iff] at no
  rw [threshold_iff] at yes
  omega

theorem cutoffs : threshold (some 318) = 137 ∧ threshold (some 319) = 136 ∧
    threshold (some 1504) = 30 ∧ threshold none = 0 := by
  refine ⟨cutoff_at (by decide) (by decide),cutoff_at (by decide) (by decide),
    cutoff_at (by decide) (by decide),?_⟩
  have t := (threshold_iff none (threshold none)).mpr le_rfl
  simpa [accept,covers,bill] using t

theorem costs : size 137 (threshold (some 318)) = 1 ∧
    size 137 (threshold (some 319)) = 69 ∧ size 137 (threshold (some 1504)) = 32 ∧
    size 137 (threshold none) = 2 := by
  obtain ⟨a,b,c,d⟩ := cutoffs
  rw [a,b,c,d]
  decide

/-- At the first cap that misses b, at least half the total still passes. -/
theorem first_miss {b : ℕ} (pos : 0 < b) (limit : b ≤ 400) :
    b/2 ≤ threshold (some (boundary b 0)) ∧
    threshold (some (boundary b 0)) < b := by
  let n := boundary b 0
  let K : ℕ := 21747000*b
  let R := (995499-150*b)^2
  have k : 0 < K := by unfold K; omega
  have hR : K ≤ R := by
    have h : 935499 ≤ 995499-150*b := by omega
    have hh := Nat.pow_le_pow_left h 2
    unfold K R
    omega
  have low : 1 ≤ n := by
    change 1 ≤ R/K
    rw [Nat.le_div_iff_mul_le k,one_mul]
    exact hR
  have pay : n*K ≤ R := Nat.div_mul_le_self R K
  have no : ¬ (n+1)*K ≤ R := by
    intro e
    have g : n+1 ≤ R/K := (Nat.le_div_iff_mul_le k).mpr e
    exact (Nat.not_succ_le_self n) g
  constructor
  · rw [← threshold_iff,basic]
    refine ⟨by omega,?_⟩
    have h1 : (n+1)*(21747000*(b/2)) ≤ n*K := by
      calc
        _ ≤ (n+n)*(21747000*(b/2)) := Nat.mul_le_mul_right _ (by omega)
        _ = n*(21747000*(b/2)+21747000*(b/2)) := by ring
        _ ≤ n*K := Nat.mul_le_mul_left _ (by unfold K;omega)
    exact (h1.trans pay).trans (Nat.pow_le_pow_left (by omega) 2)
  · by_contra! h
    rw [← threshold_iff,basic] at h
    exact no h.2

def history (b d : ℕ) (cap : Option ℕ) (u v : ℕ) := accept (value b d u v) cap

theorem all_later_distinct {b d e : ℕ} (limit : b ≤ 400)
    (hd : 2*d ≤ b) (he : 2*e ≤ b) (sameOutputs : history b d = history b e) : d = e := by
  by_cases z : b=0
  · omega
  let cap := some (boundary b 0)
  have t := first_miss (Nat.pos_of_ne_zero z) limit
  have h : code b (threshold cap) d = code b (threshold cap) e := by
    apply (code_iff hd he).mpr
    intro u v
    rw [← observed,← observed]
    exact iff_of_eq (congrArg (fun f => f cap u v = true) sameOutputs)
  rw [same hd he] at h
  dsimp only [cap] at h
  omega

/-- If any receiver may choose the later cap, every split needs its own
label. The quantification includes follow-ups using just one instrument. -/
theorem all_later_min {α : Type*} [Fintype α] {b : ℕ} (h : b ≤ 400)
    (fee : ℕ → α)
    (policy : ∀ d e, 2*d ≤ b → 2*e ≤ b → fee d = fee e → history b d = history b e) :
    b/2+1 ≤ Fintype.card α := by
  let f : Fin (b/2+1) → α := fun j => fee j.val
  have inj : Function.Injective f := by
    intro i j sameFee
    have hi : 2*i.val ≤ b := by omega
    have hj : 2*j.val ≤ b := by omega
    exact Fin.ext (all_later_distinct h hi hj (policy _ _ hi hj sameFee))
  simpa using Fintype.card_le_of_injective f inj

/-- An upper bound for fixed cap uses the actual accessible reading. -/
theorem exact_reader (cap : Option ℕ) :
    Decodes (fun z : ℕ × ℕ => bill z.1 z.2)
      (fun z u v => history (bill z.1 z.2) z.2 cap u v)
      (fun z => code (bill z.1 z.2) (threshold cap) z.2) := by
  apply (decodes_iff ..).mpr
  rintro ⟨p,d⟩ ⟨r,e⟩ h c
  dsimp only at h c ⊢
  rw [← h] at c ⊢
  have eq := (code_iff (by unfold bill;omega : 2*d ≤ bill p d)
    (by rw [h];unfold bill;omega : 2*e ≤ bill p d)).mp c
  funext u v
  rw [Bool.eq_iff_iff,history,history,observed,observed]
  exact eq u v

theorem fork :
    history 137 59 (some 319) 18 137 = true ∧
    history 137 60 (some 319) 18 137 = false ∧
    history 137 59 (some 319) 137 59 = false ∧
    history 137 60 (some 319) 137 59 = true := by decide

#print axioms basic
#print axioms threshold_iff
#print axioms observed
#print axioms update_sound
#print axioms cutoff_at
#print axioms cutoffs
#print axioms costs
#print axioms first_miss
#print axioms all_later_distinct
#print axioms all_later_min
#print axioms exact_reader
#print axioms fork
end RingLab.Later
