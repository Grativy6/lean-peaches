import Offsets
import Recover

/-! Recover the integer part of a disjoint system by the order of
its readings. No integrality assumption on the given weights. -/
namespace BinarySlices
open Finset

variable {V : Type} [DecidableEq V] {S A B : Finset V} {w : V → ℝ} {d : ℝ}

noncomputable def skeleton (w : V → ℝ) (S : Finset V) (d : ℝ) (i : V) :=
  (slot w S {i} : ℝ)*d


/-- The sum of individual positions can only overestimate the joint
position. Below one spacing of displacement it is exact. -/
theorem Spread.compare (h : Spread w S d) (three : 3 ≤ S.card)
    (cap : mass w S < ((2:ℝ)^S.card+3)*d) (a : A ⊆ S) :
    (slot w S A : ℝ)*d ≤ mass (skeleton w S d) A ∧
    (extra w S d A < d → mass (skeleton w S d) A = (slot w S A : ℝ)*d) := by
  induction A using Finset.induction_on with
  | empty => simp [mass,h.start]
  | @insert i A absent ih =>
    obtain ⟨hi,sub⟩ := insert_subset_iff.mp a
    have sum : mass w (insert i A) = mass w {i} + mass w A := by
      simp [mass,sum_insert absent]
    have inc := h.extra_mono sub a (by
      rw [sum]
      exact le_add_of_nonneg_left (h.nonneg (singleton_subset_iff.mpr hi)))
    have single := h.one_small three cap hi
    have top : slot w S (insert i A) ≤ slot w S {i} + slot w S A := by
      by_contra! high
      have gap : (slot w S {i} : ℝ) + (slot w S A : ℝ) + 1 ≤
          (slot w S (insert i A) : ℝ) := by exact_mod_cast high
      unfold extra at inc single
      linarith [mul_le_mul_of_nonneg_right gap h.pos.le]
    rw [mass,sum_insert absent]
    change _ ≤ (slot w S {i} : ℝ)*d + mass (skeleton w S d) A ∧
      (_ → (slot w S {i} : ℝ)*d + mass (skeleton w S d) A = _)
    constructor
    · have t : (slot w S (insert i A) : ℝ) ≤ (slot w S {i} : ℝ) + slot w S A := by
        exact_mod_cast top
      linarith [(ih sub).1,mul_le_mul_of_nonneg_right t h.pos.le]
    intro lo
    have eq : slot w S (insert i A) = slot w S {i} + slot w S A := by
      refine le_antisymm top ?_
      by_contra! strict
      have gap : (slot w S (insert i A) : ℝ) + 1 ≤ (slot w S {i} : ℝ) + slot w S A := by
        exact_mod_cast strict
      have one := (h.between (singleton_subset_iff.mpr hi)).1
      have rest := (h.between sub).1
      unfold extra at lo one rest
      linarith [mul_le_mul_of_nonneg_right gap h.pos.le]
    rw [(ih sub).2 (inc.trans_lt lo),eq,Nat.cast_add,add_mul]

theorem Spread.below_half (h : Spread w S d) (three : 3 ≤ S.card)
    (cap : mass w S < ((2:ℝ)^S.card+3)*d) (a : A ⊆ S) (b : B ⊆ S)
    (lt : mass w A < mass w B) (low : 2*mass w A ≤ mass w S) :
    mass (skeleton w S d) A + d ≤ mass (skeleton w S d) B := by
  rw [(h.compare three cap a).2 (h.half cap a low)]
  apply le_trans _ (h.compare three cap b).1
  have le : (slot w S A : ℝ) + 1 ≤ slot w S B := by exact_mod_cast h.position a b lt
  simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right le h.pos.le

theorem Spread.same_order (h : Spread w S d) (three : 3 ≤ S.card)
    (cap : mass w S < ((2:ℝ)^S.card+3)*d) (a : A ⊆ S) (b : B ⊆ S)
    (lt : mass w A < mass w B) :
    mass (skeleton w S d) A + d ≤ mass (skeleton w S d) B := by
  by_cases low : 2*mass w A ≤ mass w S
  · exact h.below_half three cap a b lt low
  have pair : ∀ {T : Finset V}, T ⊆ S → ∀ u : V → ℝ,
      mass u (S \ T) + mass u T = mass u S := fun {_} ht u => sum_sdiff ht
  have gap := h.below_half three cap (sdiff_subset (t := B)) (sdiff_subset (t := A))
    (by linarith [pair a w,pair b w]) (by linarith [pair b w])
  linarith [pair a (skeleton w S d),pair b (skeleton w S d)]

theorem Spread.separated (h : Spread w S d)
    (three : 3 ≤ S.card) (cap : mass w S < ((2:ℝ)^S.card+3)*d) : apart (skeleton w S d) S d := by
  intro A a B b ne
  rcases h.spaced _ a _ b ne with hi|hi
  · exact Or.inl (h.same_order three cap a b (by linarith [h.pos]))
  exact Or.inr (h.same_order three cap b a (by linarith [h.pos]))

theorem Spread.ranks (h : Spread w S d)
    (three : 3 ≤ S.card) (cap : mass w S < ((2:ℝ)^S.card+3)*d) {i : V} (hi : i ∈ S) :
    smaller (skeleton w S d) S i = smaller w S i := by
  have order (x y : V) (hx : x ∈ S) (hy : y ∈ S) (lt : w x < w y) :
      skeleton w S d x < skeleton w S d y := by
    have gap := h.same_order three cap (singleton_subset_iff.mpr hx) (singleton_subset_iff.mpr hy)
      (by simpa [mass])
    simp only [mass,sum_singleton] at gap
    linarith [h.pos]
  ext x
  simp only [smaller,mem_filter]
  constructor
  · rintro ⟨mem,lt⟩
    refine ⟨mem,?_⟩
    by_contra! ge
    have ne : x ≠ i := fun eq => lt.ne (congrArg (skeleton w S d) eq)
    exact lt.not_gt (order i x hi mem (strict_weights h.pos h.spaced hi mem ne ge))
  exact fun ⟨mem,lt⟩ => ⟨mem,order _ _ mem hi lt⟩

/-- There are at most 2^r sums below the weight of rank r.
Only the smaller weights can contribute to them. -/
theorem Spread.limits (h : Spread w S d) {i : V} (hi : i ∈ S) :
    2*d ≤ skeleton w S d i ∧
    skeleton w S d i ≤ ((2:ℝ)^(smaller w S i).card+1)*d := by
  have sub : below w S {i} ⊆ (smaller w S i).powerset := by
    intro A ha
    obtain ⟨incl,lt⟩ := mem_filter.mp ha
    simp only [mass,sum_singleton] at lt
    have sa := mem_powerset.mp incl
    apply mem_powerset.mpr
    intro j hj
    have top : w j ≤ mass w A :=
      single_le_sum (f:=w) (fun r hr => by linarith [h.large r (sa hr),h.pos]) hj
    exact mem_filter.mpr ⟨sa hj,top.trans_lt lt⟩
  have upper := card_le_card sub
  rw [card_powerset] at upper
  have low : 0 < (below w S {i}).card := by
    refine card_pos.mpr ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩⟩
    simp only [mass,sum_empty,sum_singleton]
    linarith [h.large i hi,h.pos]
  have multi : ({i} : Finset V) ≠ S := by
    intro eq
    have two := h.two
    rw [← eq,card_singleton] at two
    omega
  have e : slot w S {i} = (below w S {i}).card + 1 := by simp [slot,bonus,multi]
  unfold skeleton
  rw [e]
  constructor <;> apply mul_le_mul_of_nonneg_right _ h.pos.le
  · exact_mod_cast (show 2 ≤ (below w S {i}).card+1 by omega)
  exact_mod_cast Nat.add_le_add_right upper 1

theorem Spread.identify (h : Spread w S d)
    (three : 3 ≤ S.card) (cap : mass w S < ((2:ℝ)^S.card+3)*d) {i : V} (hi : i ∈ S) :
    skeleton w S d i = edge (smaller w S i).card * d := by
  have r := from_ranks S h.pos (h.separated three cap) (fun _ a => (h.limits a).1)
    (fun _ a => by rw [h.ranks three cap a]; exact (h.limits a).2)
  have result := r.1 i hi
  rwa [h.ranks three cap hi] at result


theorem Spread.sum_slot (h : Spread w S d) (three : 3 ≤ S.card)
    (cap : mass w S < ((2:ℝ)^S.card+3)*d) (a : A ⊆ S) :
    mass (skeleton w S d) A = (slot w S A : ℝ)*d := by
  have full := (from_ranks S h.pos (h.separated three cap) (fun _ a => (h.limits a).1)
    (fun _ a => by rw [h.ranks three cap a]; exact (h.limits a).2)).2 h.two
  have eq := h.mirror a
  rw [h.finish] at eq
  have same : (slot w S A : ℝ) + slot w S (S \ A) = 2^S.card+1 := by exact_mod_cast eq
  have total : mass (skeleton w S d) (S \ A) + mass (skeleton w S d) A =
      mass (skeleton w S d) S := sum_sdiff a
  rw [full,←same,add_mul] at total
  linarith [(h.compare three cap a).1,
    (h.compare three cap (show S \ A ⊆ S from sdiff_subset)).1]

#print axioms Spread.identify
#print axioms Spread.sum_slot
end BinarySlices
