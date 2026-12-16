import Positions

/-! The position of a sum, and its displacement from that position times
the required spacing. With less than one extra spacing after the boundary
the displacements add without a carry. -/
namespace BinarySlices
open Finset

variable {V : Type} [DecidableEq V] {w : V → ℝ} {d : ℝ} {S A B : Finset V}

omit [DecidableEq V] in
theorem Spread.nonneg (h : Spread w S d) (a : A ⊆ S) : 0 ≤ mass w A :=
  sum_nonneg fun i hi => by linarith [h.large _ (a hi),h.pos]

theorem Spread.start (h : Spread w S d) : slot w S ∅ = 0 := by
  have nil : below w S ∅ = ∅ := by
    apply eq_empty_of_forall_notMem
    intro t ht
    obtain ⟨sub,lt⟩ := mem_filter.mp ht
    exact (h.nonneg (mem_powerset.mp sub)).not_gt (by simpa [mass] using lt)
  simp [slot,bonus,nil]

theorem Spread.finish (h : Spread w S d) : slot w S S = 2^S.card+1 := by
  have live : S ≠ ∅ := ne_empty_iff_nonempty.mpr (card_pos.mp (by have := h.two; omega))
  have all : below w S S = S.powerset.erase S := by
    ext T
    simp only [below,mem_filter,mem_erase,mem_powerset]
    exact ⟨fun ⟨a,b⟩ => ⟨fun eq => b.ne (congrArg (mass w) eq),a⟩,
      fun ⟨ne,a⟩ => ⟨a,by linarith [h.room a ne,h.pos]⟩⟩
  have size := card_erase_add_one (mem_powerset.mpr (Subset.refl S))
  rw [card_powerset] at size
  unfold slot bonus
  rw [all, ite_eq_right live,ite_eq_left (rfl : S = S)]
  omega

theorem Spread.position (h : Spread w S d) (a : A ⊆ S) (b : B ⊆ S)
    (lt : mass w A < mass w B) : slot w S A < slot w S B := by
  have inc : below w S A ⊂ below w S B := by
    refine ⟨?_,fun bad => lt_irrefl _ (mem_filter.mp
      (bad (mem_filter.mpr ⟨mem_powerset.mpr a,lt⟩))).2⟩
    intro U hu
    have pair := mem_filter.mp hu
    exact mem_filter.mpr ⟨pair.1,pair.2.trans lt⟩
  have small : A ≠ S := by
    intro eq
    rw [eq] at lt
    have different : B ≠ S := fun same => lt.ne (congrArg (mass w) same.symm)
    linarith [h.room b different,h.pos]
  have live : B ≠ ∅ := by
    rintro rfl
    have nil : mass w ∅ = 0 := by simp [mass]
    linarith [h.nonneg a]
  have bonus_le : bonus S A ≤ bonus S B := by
    unfold bonus
    split_ifs <;> omega
  exact Nat.add_lt_add_of_lt_of_le (card_lt_card inc) bonus_le

theorem Spread.between (h : Spread w S d) (a : A ⊆ S) :
    0 ≤ extra w S d A ∧ extra w S d A ≤ mass w S - ((2:ℝ)^S.card+1)*d := by
  have hi : mass w A ≤ mass w S := by
    by_cases yes : A=S
    · rw [yes]
    linarith [h.room a yes,h.pos]
  have zero : mass w ∅ = 0 := by simp [mass]
  have l := h.extra_mono (empty_subset S) a (by rw [zero]; exact h.nonneg a)
  have r := h.extra_mono a (Subset.refl _) hi
  simp only [extra,h.start,h.finish,zero,Nat.cast_zero,zero_mul,sub_self,
    Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] at l r
  exact ⟨l,r⟩


/-- Complementation reverses the order, including the extra two end steps. -/
theorem Spread.mirror (h : Spread w S d) (a : A ⊆ S) :
    slot w S A + slot w S (S \ A) = slot w S S := by
  by_cases first : A = ∅
  · simp [first,h.start]
  by_cases full : A=S
  · simp [full,h.start]
  have non : S \ A ≠ ∅ := ne_empty_iff_nonempty.mpr
    (sdiff_nonempty.mpr fun k => full (Subset.antisymm a k))
  have proper : S \ A ≠ S := fun e =>
    first ((Finset.sdiff_sdiff_eq_self a).symm.trans (by simp [e]))
  let high := S.powerset \ insert A (below w S A)
  have mem (B : Finset V) : B ∈ high ↔ B ⊆ S ∧ mass w A < mass w B := by
    simp only [high,mem_sdiff,mem_powerset,mem_insert,below,mem_filter]
    constructor
    · rintro ⟨b,no⟩
      have ne : B ≠ A := fun eq => no (.inl eq)
      rcases h.spaced _ b _ a ne with k|k
      · exact (no (.inr ⟨b,by linarith [h.pos]⟩)).elim
      exact ⟨b,by linarith [h.pos]⟩
    rintro ⟨b,lt⟩
    exact ⟨b,fun h => h.elim (fun eq => lt.ne (congrArg (mass w) eq.symm))
      (fun k => lt.not_gt k.2)⟩
  have diff (T : Finset V) (sub : T ⊆ S) :
      mass w (S \ T) + mass w T = mass w S := sum_sdiff sub
  have eq : high.card = (below w S (S \ A)).card := by
    refine card_bij' (fun T _ => S \ T) (fun T _ => S \ T) ?_ ?_ ?_ ?_
    · intro T ht
      obtain ⟨sub,hi⟩ := (mem T).mp ht
      exact mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,by linarith [diff T sub,diff A a]⟩
    · intro T ht
      obtain ⟨sub,hi⟩ := mem_filter.mp ht
      exact (mem _).mpr ⟨sdiff_subset,by linarith [diff T (mem_powerset.mp sub),diff A a]⟩
    · exact fun T ht => Finset.sdiff_sdiff_eq_self ((mem T).mp ht).1
    · exact fun T ht => Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp ht).1)
  have inc : insert A (below w S A) ⊆ S.powerset :=
    insert_subset (mem_powerset.mpr a) (filter_subset _ _)
  have fresh : A ∉ below w S A := fun h => lt_irrefl _ (mem_filter.mp h).2
  have count : high.card + (insert A (below w S A)).card = 2^S.card :=
    (card_sdiff_add_card_eq_card inc).trans (card_powerset S)
  rw [card_insert_of_notMem fresh,eq] at count
  rw [h.finish]
  simp only [slot,bonus,ite_eq_right first,ite_eq_right full,ite_eq_right non,ite_eq_right proper]
  omega

theorem Spread.half (h : Spread w S d) (cap : mass w S < ((2:ℝ)^S.card+3)*d)
    (a : A ⊆ S) (small : 2*mass w A ≤ mass w S) : extra w S d A < d := by
  have pair : mass w (S \ A) + mass w A = mass w S := sum_sdiff a
  have le := h.extra_mono a sdiff_subset (by linarith : mass w A ≤ mass w (S \ A))
  have sum := h.mirror a
  rw [h.finish] at sum
  have equal : (slot w S A : ℝ) + slot w S (S \ A) = 2^S.card+1 := by exact_mod_cast sum
  unfold extra at le ⊢
  linarith [congrArg (fun r => r*d) equal]

theorem Spread.one_small (h : Spread w S d) (three : 3 ≤ S.card)
    (cap : mass w S < ((2:ℝ)^S.card+3)*d) {x : V} (hx : x ∈ S) :
    extra w S d {x} < d := by
  have sub : S.erase x ⊆ S := erase_subset _ _
  have split : w x + mass w (S.erase x) = mass w S := add_sum_erase _ _ hx
  have lo := lower_mass (S := S.erase x) (by rw [card_erase_of_mem hx];omega) h.pos
    (fun _ u _ v => h.spaced _ (u.trans sub) _ (v.trans sub))
    (fun i hi => h.large _ (sub hi))
  have ne : ({x} : Finset V) ≠ S.erase x := by
    intro eq
    have : x ∈ S.erase x := eq ▸ mem_singleton_self _
    exact (mem_erase.mp this).1 rfl
  have alt := h.spaced {x} (singleton_subset_iff.mpr hx) _ sub ne
  apply h.half cap (singleton_subset_iff.mpr hx)
  rw [← card_erase_add_one hx,pow_succ] at cap
  have one : mass w {x} = w x := by simp [mass]
  rcases alt with lt|lt <;> linarith [h.pos]

#print axioms Spread.mirror
#print axioms Spread.half
end BinarySlices
