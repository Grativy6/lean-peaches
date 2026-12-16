import Prices
import FlatPrice

/-! The early conflict and the later flat step on 4566 are separate.
All statements quantify over unrestricted finite rosters. -/
namespace PrimeWorkshop.Handle
open Frontier

def cost : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 6
  | 4 | 5 => 10
  | _+6 => 11

def plan (early : Bool) : ℕ → Roster
  | 0 => {761}
  | 1 => {3,761}
  | 2 => if early then [3,11,83,761].toFinset else three
  | 3 => if early then six 13 else insert 7 (six 13)
  | 4 | 5 => ten
  | _+6 => pool.toFinset

variable {D : Roster} {k : ℕ}

theorem low {k : ℕ} (ok : serves 4566 k D) : cost k ≤ D.card := by
  match k with
  | 0 => exact Finset.card_pos.mpr (nonempty ok)
  | 1 => exact low1 ok
  | 2 =>
    by_contra! small
    rw [only2 ok small.le] at small
    exact (by decide : ¬three.card < cost 2) small
  | 3 =>
    by_contra! small
    rcases only3 ok small.le with a|b
    · rw [a] at small
      exact (by decide : ¬(six 13).card < cost 3) small
    rw [b] at small
    exact (by decide : ¬(six 4561).card < cost 3) small
  | 4 =>
    by_contra! small
    obtain ⟨p,hp,eq⟩ := only4 ok small.le
    have size : ∀ p ∈ names, (insert p nine.toFinset).card = 10 := by decide +kernel
    rw [eq,size p hp] at small
    exact (by decide : ¬10 < cost 4) small
  | 5 => exact low (k:=4) (reduce (by decide) ok)
  | j+6 =>
    have sub := force6 (reduce (by omega : 6 ≤ j+6) ok)
    exact (show 11 ≤ pool.toFinset.card by decide).trans (Finset.card_le_card sub)
termination_by k

theorem run (e : Bool) : Monotone (plan e) ∧ ∀ k, serves 4566 k (plan e k) := by
  constructor
  · apply monotone_nat_of_le_succ
    intro k
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 => cases e <;> decide +kernel
    | _+6 => exact Finset.Subset.refl _
  intro k
  match k with
  | 0 =>
    intro I ok _
    have nil : I = [] := by simpa using ok.1
    subst I
    exact ⟨761,by simp [plan],by norm_num,by simp [value]⟩
  | 1 => exact firstTwo
  | 2 => cases e;exact atTwo;exact spareTwo
  | 3 =>
    cases e
    · intro I ok ne
      obtain ⟨p,mem,h⟩ := left I ok ne
      exact ⟨p,Finset.mem_insert_of_mem mem,h⟩
    exact left
  | 4 => exact reduce (by decide) atFive
  | 5 => exact atFive
  | _+6 => exact whole _

theorem payment (e : Bool) (k : ℕ) :
    (plan e k).card = cost k + if k = (if e then 2 else 3) then 1 else 0 := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 => cases e <;> decide +kernel
  | j+6 =>
    rw [ite_eq_right (show j+6 ≠ (if e then 2 else 3) by split <;> omega),add_zero]
    exact (show pool.toFinset.card = 11 by decide)

theorem minimum_price (k b : ℕ) :
    (∃ D : Roster, serves 4566 k D ∧ D.card ≤ b) ↔ cost k ≤ b := by
  constructor
  · rintro ⟨D,h,le⟩
    exact (low h).trans le
  intro le
  let e := decide (k ≠ 2)
  have free : k ≠ (if e then 2 else 3) := by
    by_cases two : k = 2 <;> simp [e,two]
  exact ⟨_,(run e).2 k,by rwa [payment,ite_eq_right free,add_zero]⟩

theorem stable_five : stable 4566 4 ten :=
  ⟨⟨reduce (by decide) atFive,fun _ ok => (show ten.card = cost 4 by decide).le.trans
    (low ok)⟩,atFive⟩

theorem at_five (D : Roster) : best 4566 5 D ↔ D = ten := by
  have best5 : best 4566 5 ten :=
    ⟨atFive,fun _ ok => (show ten.card = cost 5 by decide).le.trans (low ok)⟩
  have unique := flat_price (by decide : 2 ≤ 4566) stable_five.1 best5 rfl
  exact ⟨fun h => unique.unique h best5,fun eq => eq.symm ▸ best5⟩

theorem broken (A B : Roster) (first : serves 4566 2 A) (second : serves 4566 3 B)
    (carry : A ⊆ B) : 4 ≤ A.card ∨ 7 ≤ B.card := by
  by_contra! small
  rw [only2 first (by omega)] at carry
  rcases only3 second (by omega) with a|b
  · rw [a] at carry
    exact (by decide : ¬three ⊆ six 13) carry
  rw [b] at carry
  exact (by decide : ¬three ⊆ six 4561) carry

theorem can_keep (W : ℕ → Prop) :
    (∃ L : ℕ → Roster, Monotone L ∧ (∀ k, serves 4566 k (L k)) ∧
      ∀ k, W k → (L k).card = cost k) ↔ ¬(W 2 ∧ W 3) := by
  constructor
  · rintro ⟨L,m,h,eq⟩ ⟨a,b⟩
    have p := broken _ _ (h 2) (h 3) (m (by decide))
    rw [eq 2 a,eq 3 b] at p
    exact (by decide : ¬(4 ≤ cost 2 ∨ 7 ≤ cost 3)) p
  intro h
  by_cases two : W 2
  · refine ⟨_,(run false).1,(run false).2,?_⟩
    intro k hk
    have ne : k ≠ 3 := by rintro rfl;exact h ⟨two,hk⟩
    simp [payment,ne]
  refine ⟨_,(run true).1,(run true).2,?_⟩
  intro k hk
  have ne : k ≠ 2 := by rintro rfl;contradiction
  simp [payment,ne]

#print axioms minimum_price
#print axioms can_keep
#print axioms at_five

end PrimeWorkshop.Handle
