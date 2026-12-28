import WholeBlocks

noncomputable section
namespace Orchard
open Finset
open scoped Classical
variable {f : Reading} {B m n a q C : ℕ} {fail : Finset ℕ}

def misses (f : Reading) (B a n : ℕ) :=
  (Ico a (a+n)).filter fun i => ¬preserves f B (2^i)

def thin (f : Reading) (B q : ℕ) :=
  ∃ N : ℕ, ∀ a n, N≤n → q*(misses f B a n).card<n

theorem short_window (test : accepts f B m (m/3) fail) (room : n≤m/3) :
    (misses f B m n).card≤fail.card := by
  apply card_le_card_of_injOn (fun i => 2^(i-m))
  · intro i bad
    obtain ⟨h,no⟩ := mem_filter.mp bad
    have := mem_Ico.mp h
    by_contra miss
    have copy := test (2^(i-m)) (Nat.pow_lt_pow_right (by decide) (by omega)) miss
    rw [← pow_add,Nat.add_sub_of_le this.1] at copy
    exact no copy
  · intro x u y v eq
    have h : x-m=y-m := Nat.pow_right_injective (by decide : 1<2) eq
    have := mem_Ico.mp (mem_filter.mp u).1
    have := mem_Ico.mp (mem_filter.mp v).1
    omega

theorem join (f : Reading) (B a n m : ℕ) :
    (misses f B a (n+m)).card ≤ (misses f B a n).card + (misses f B (a+n) m).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i p
  obtain ⟨h,t⟩ := mem_filter.mp p
  have := mem_Ico.mp h
  apply mem_union.mpr
  by_cases r : i<a+n
  · exact Or.inl (mem_filter.mpr ⟨mem_Ico.mpr (by omega),t⟩)
  · exact Or.inr (mem_filter.mpr ⟨mem_Ico.mpr (by omega),t⟩)

theorem uniform (h : cover f) (B q : ℕ) : thin f B q := by
  obtain ⟨c,start,exceptions,safe⟩ := h
  let L := 2*q*c B+1
  let A := start B+4*L
  have pos : 0<L := by unfold L;omega
  have bound (a n : ℕ) : 2*q*(misses f B a n).card≤n+2*q*A := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases small : n≤A
      · have r := card_filter_le (Ico a (a+n)) (fun i => ¬preserves f B (2^i))
        rw [Nat.card_Ico,Nat.add_sub_cancel_left] at r
        exact le_trans (Nat.mul_le_mul_left _ (r.trans small)) (Nat.le_add_left _ _)
      · have high : start B≤a+(n-L) := by unfold A at *;omega
        have fit : L≤(a+(n-L))/3 := by unfold A at *;omega
        obtain ⟨p,t⟩ := safe _ _ high
        have u := (short_window t fit).trans p
        have sum := join f B a (n-L) L
        rw [Nat.sub_add_cancel (by unfold A at *;omega : L≤n)] at sum
        have size := Nat.mul_le_mul_left (2*q) (sum.trans (Nat.add_le_add_left u _))
        rw [Nat.mul_add] at size
        have prev := ih (n-L) (by omega)
        unfold A L at *
        omega
  refine ⟨2*q*A+1,fun a n gt => ?_⟩
  have test := bound a n
  rw [Nat.mul_assoc] at test
  omega

end Orchard
