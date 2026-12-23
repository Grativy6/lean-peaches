import CopyCost

noncomputable section
namespace Stripes.Mass
open Finset Slide Phase Density Window.Roots Filter Topology

variable {b m l R J H e z n g D v t : ℕ}

def available (b : ℕ) := (places b).card-b%2

theorem double_count (ctx : Window b m l R J H e z n g D v) :
    (∑ t ∈ Icc 1 (2^l), added b m t) ≤ (n-1)*available b := by
  let f (t x : ℕ) := if x ∈ seen b m g R t then 1 else 0
  have each (t : ℕ) (ht : t ∈ Icc 1 (2^l)) :
      added b m t ≤ ∑ x ∈ slots b, f t x := by
    have low := (mem_Icc.mp ht).2
    have same : (slots b).filter (fun x => x ∈ seen b m g R t) = seen b m g R t := by
      ext i
      exact mem_filter.trans (and_iff_right_of_imp fun hit => slot_subset ctx low hit)
    have eq := congrArg card same
    rw [card_filter] at eq
    exact (accounting ctx low).2.trans eq.ge
  have later (x : ℕ) (_ : x ∈ slots b) :
      (∑ t ∈ Icc 1 (2^l), f t x) ≤ n-1 := by
    have := per_slot ctx x
    rw [card_filter] at this
    exact this
  apply (sum_le_sum each).trans
  rw [sum_comm]
  apply (sum_le_sum later).trans
  rw [sum_const,smul_eq_mul,slot_count,mul_comm]
  exact le_rfl

/-- The height assumptions are the same as those for the
    multiplier count. No increase in the starting width is needed. -/
theorem schedule (room : reserve b m ^2 < m) (low : 3*l ≤ m) :
    ∃ R J H e z n g D v, Window b m l R J H e z n g D v := by
  let g := Slide.gap b m
  let e := reserve b m
  let n := tests b
  let R := m+l+1
  let H := (n+2)*m
  let c := (b+1).factorial
  let D := horizon b+c+(b+1)*g
  have length : 50 ≤ g := by unfold g Slide.gap extra;omega
  have cap : (b+3)*g=b*g+3*g := by ring
  have fees : e=100+c+(b+1)*horizon b+(slopeOrder b).natAbs+b+1+(b+3)*g := rfl
  have lt : 100 ≤ e := by omega
  have upper : e^2 < m := room
  have price : 100*e ≤ m := by nlinarith
  have mult : (b+1)*g=b*g+g := by ring
  have width : D ≤ e := by
    have := Nat.mul_le_mul_right (horizon b) (show 1 ≤ b+1 by omega)
    unfold D
    omega
  have sizes : Sizes b m l R H (H+R) e (m-(l+3*e)) n g (b+1+g*b) := by
    refine ⟨low,rfl,rfl,rfl,by omega,rfl,address_room _ _ _ low (by omega),rfl,?_,?_,
      ?_,lt,price⟩
    · rw [mul_comm g b];omega
    · omega
    · omega
  obtain ⟨small,rules⟩ := Frequency.automatic_scale b g c length Nat.lt_two_pow_self m
    (lt_of_le_of_lt (Nat.pow_le_pow_left width 2) upper)
  refine ⟨_,_,_,_,_,_,_,D,_,sizes,?_⟩
  intro t below
  have fit : row b m t < 2^R := by
    rw [sizes.cap,pow_succ,pow_add,row]
    have first := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right m l)
    rw [pow_add] at first
    have := Nat.mul_le_mul_left (2^m) below
    omega
  have early : tri D+3*R < 2^g := by
    have triLow : tri D ≤ D^2 := by
      unfold tri
      have base : 4 ≤ D := rules.1
      have : D*(D+1) ≤ 2*D^2 := by nlinarith
      omega
    have high := sizes.high
    have := (Slide.twice sizes).1
    have := Nat.pow_le_pow_left width 2
    unfold R at *
    omega
  exact start_of_scale rules (by rw [row,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small])
    (by unfold R;omega) fit early

theorem range_charge (room : reserve b m ^2 < m) (low : 3*l ≤ m) :
    (∀ t ≤ 2^l, deficit (row b m t)=deficit b+2*added b m t ∧ added b m t ≤ available b) ∧
    (∑ t ∈ Icc 1 (2^l), added b m t) ≤ (tests b-1)*available b := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ctx⟩ := schedule room low
  refine ⟨?_,by rw [← ctx.sizes.many];exact double_count ctx⟩
  intro t ht
  obtain ⟨eq,le⟩ := accounting ctx ht
  exact ⟨eq,le.trans ((card_le_card (slot_subset ctx ht)).trans (slot_count b).le)⟩

theorem total (b : ℕ) :
    ∀ᶠ m : ℕ in atTop,
      (∀ t ≤ 2^(m/3), deficit (row b m t)=deficit b+2*added b m t ∧
        added b m t ≤ available b) ∧
      (∑ t ∈ Icc 1 (2^(m/3)), added b m t) ≤ (3*b-1)*available b := by
  filter_upwards [eventually_room b] with m huge
  have facts := range_charge (l:=m/3) huge (by omega)
  by_cases zero : b=0
  · subst b
    have none : available 0=0 := by unfold available;have := Density.root_cap 0;omega
    simpa [none] using facts
  simpa only [tests,max_eq_right (by omega : 2 ≤ 3*b)] using facts

end Stripes.Mass
