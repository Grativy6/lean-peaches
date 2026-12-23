import BandSpacing

namespace Stripes.Binary
open Expansion Finset

variable {m n a b y z : ℕ} {F : Finset ℕ}

/-- All the square passes in the prescribed strip are exhausted by
    the two signs. -/
theorem either_sign (late : 28 ≤ m) (one : Mirror m y) (two : Mirror m z) :
    y=z ∨ y+z=3*2^(m-6) := by
  have left := original_square one.test
  have right := original_square two.test
  rw [show m-5=m-6+1 by omega] at left right
  have step : 2^(m-5)=2*2^(m-6) := by
    rw [← pow_succ',show m-6+1=m-5 by omega]
  have yl := one.floor
  have zl := two.floor
  have yh := one.top
  have zh := two.top
  rcases same_square left right with plus|minus
  · have eq : z ≡ y [MOD 2^(m-6)] := Nat.modEq_iff_dvd.mpr (by simpa using plus)
    have := (Nat.ModEq.sub_right zl yl eq).eq_of_lt_of_lt (by omega) (by omega)
    omega
  have div : 2^(m-6) ∣ y+z := by exact_mod_cast minus
  have even : 2 ∣ 2^(m-6) := by
    simpa only [pow_one] using pow_dvd_pow (2:ℕ) (by omega : 1 ≤ m-6)
  have odd : ¬2 ∣ y := by rw [← even_iff_two_dvd,Nat.not_even_iff_odd];exact one.odd
  obtain ⟨r,form⟩ := div
  have low : 2 < r := by
    by_contra! small
    have := Nat.mul_le_mul_left (2^(m-6)) small
    omega
  have high : r < 4 := by
    by_contra! large
    have := Nat.mul_le_mul_left (2^(m-6)) large
    omega
  rw [form,show r=3 by omega,mul_comm]
  exact Or.inr rfl

theorem all_signs (late : 28 ≤ m) :
    ∃ y z, y≠z ∧ y+z=3*2^(m-6) ∧ (∀ x, Mirror m x ↔ x=y ∨ x=z) ∧
      (Full m (right 1 3 m y) ∨ Full m (right 1 3 m z)) := by
  obtain ⟨y,z,one,two,eq,diff⟩ := pair_exists late
  refine ⟨y,z,diff,eq,?_,pair_full late one two eq⟩
  intro x
  constructor
  · intro test
    have := either_sign late test one
    omega
  rintro (rfl|rfl)
  · exact one
  · exact two

theorem miss_unique (late : 28 ≤ m) (one : Mirror m y) (two : Mirror m z)
    (bad : ¬Full m (right 1 3 m y)) (other : ¬Full m (right 1 3 m z)) : y=z := by
  rcases either_sign late one two with eq|pair
  · exact eq
  exact ((pair_full late one two pair).elim bad other).elim

theorem at_most_two (yes : ∀ k ∈ F, 28 ≤ k ∧ Miss k)
    (close : ∀ i ∈ F, ∀ j ∈ F, 10000*j ≤ 14999*i) : F.card ≤ 2 := by
  by_cases nonempty : F.Nonempty
  · let k := F.min' nonempty
    have mem : k ∈ F := F.min'_mem _
    obtain ⟨late,bad⟩ := yes k mem
    have sub : F ⊆ {k,k+1} := by
      intro j inside
      have le : k ≤ j := F.min'_le _ inside
      have price := close k mem j inside
      have small : j < k+2 := by
        by_contra! gap
        exact price.not_gt (wide_gap late bad (yes _ inside).2 gap)
      simp only [mem_insert,mem_singleton];omega
    exact (card_le_card sub).trans (by simp)
  rw [not_nonempty_iff_eq_empty.mp nonempty];simp

theorem four_per_doubling (M : ℕ)
    (yes : ∀ k ∈ F, 28 ≤ k ∧ Miss k ∧ M ≤ k ∧ k ≤ 2*M) : F.card ≤ 4 := by
  let first := fun k : ℕ => 5*k ≤ 7*M
  have left : (F.filter first).card ≤ 2 := by
    apply at_most_two
    · intro k mem
      obtain ⟨old,fail,_⟩ := yes k (mem_filter.mp mem).1
      exact ⟨old,fail⟩
    intro i inside j other
    have lo := (yes i (mem_filter.mp inside).1).2.2.1
    have hi : 5*j ≤ 7*M := (mem_filter.mp other).2
    omega
  have right : (F.filter (fun k => ¬first k)).card ≤ 2 := by
    apply at_most_two
    · intro k mem
      obtain ⟨old,fail,_⟩ := yes k (mem_filter.mp mem).1
      exact ⟨old,fail⟩
    intro i inside j other
    have lo : ¬5*i ≤ 7*M := (mem_filter.mp inside).2
    have hi := (yes j (mem_filter.mp other).1).2.2.2
    omega
  rw [← card_filter_add_card_filter_not (s:=F) first]
  exact Nat.add_le_add left right

theorem cumulative (d : ℕ)
    (yes : ∀ k ∈ F, 28 ≤ k ∧ Miss k ∧ k ≤ 12000000*2^d) : F.card ≤ 4*d := by
  induction d generalizing F with
  | zero =>
    have empty : F=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro k mem
      obtain ⟨late,lost,cap⟩ := yes k mem
      exact (after_plan late lost).not_ge (by simpa using cap)
    simp [empty]
  | succ d ih =>
    let M := 12000000*2^d
    have head : (F.filter (· ≤ M)).card ≤ 4*d := by
      apply ih
      intro k mem
      obtain ⟨inside,small⟩ := mem_filter.mp mem
      exact ⟨(yes k inside).1,(yes k inside).2.1,small⟩
    have tail : (F.filter (fun k => ¬k ≤ M)).card ≤ 4 := by
      apply four_per_doubling M
      intro k mem
      obtain ⟨inside,large⟩ := mem_filter.mp mem
      obtain ⟨late,lost,top⟩ := yes k inside
      rw [pow_succ,← mul_assoc,mul_comm _ 2] at top
      exact ⟨late,lost,by omega,top⟩
    rw [← card_filter_add_card_filter_not (s:=F) (· ≤ M),Nat.mul_succ]
    exact Nat.add_le_add head tail

end Stripes.Binary
