import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Weighted three-level bound for the ordered graph in the response-counting
argument. No regularity or asymptotic claims are needed in this file. -/
noncomputable section
namespace RingLab.LineCapacity
open Finset
open scoped Classical

abbrev Rel := ℕ → ℕ → Prop
def row (R : Rel) (s : Finset ℕ) (i : ℕ) := s.filter (R i)
def total (R : Rel) (s : Finset ℕ) : ℝ := ∑ i ∈ s, ((row R s i).card : ℝ)

structure Board where
  H : Rel
  P : Rel
  under : ∀ {i j}, H i j → P i j
  forward : ∀ {i j}, P i j → i < j
  gap : ∀ {i j k}, H i j → H i k → ¬P j k

variable (G : Board)

theorem ordered {i j : ℕ} (h : G.H i j) : i < j := G.forward (G.under h)

def adj (R : Rel) (i j : ℕ) := R i j ∨ R j i

theorem triangle {i j k : ℕ} (hi : adj G.H k i) (hj : adj G.H k j) :
    ¬ G.H i j := by
  intro e
  rcases hi with hi|hi <;> rcases hj with hj|hj
  · exact G.gap hi hj (G.under e)
  · have a := ordered G hi
    have b := ordered G hj
    have c := ordered G e
    omega
  · exact G.gap hi e (G.under hj)
  · exact G.gap e hi (G.under hj)

theorem swap (R : Rel) (s t : Finset ℕ) :
    (∑ i ∈ s, ((row R t i).card : ℝ)) = ∑ j ∈ t, ((row (flip R) s j).card : ℝ) := by
  have count (Q : Rel) (u : Finset ℕ) (i : ℕ) :
      ((row Q u i).card : ℝ) = ∑ j ∈ u, if Q i j then (1:ℝ) else 0 := by
    rw [← sum_filter]
    simp [row]
  simp_rw [count]
  rw [sum_comm]
  rfl

theorem split {R : Rel} (dir : ∀ {i j}, R i j → i < j) (s : Finset ℕ) (i : ℕ) :
    ((row R s i).card : ℝ) + (row (flip R) s i).card = (row (adj R) s i).card := by
  have union : row (adj R) s i = row R s i ∪ row (flip R) s i := by
    ext j
    simp [row,adj,flip, and_or_left]
  have dis : Disjoint (row R s i) (row (flip R) s i) := by
    refine disjoint_left.mpr ?_
    intro j a b
    have e := dir (mem_filter.mp a).2
    have f := dir (mem_filter.mp b).2
    omega
  rw [union,card_union_of_disjoint dis,Nat.cast_add]

theorem half (s : Finset ℕ) :
    2 * total (· < ·) s = (s.card : ℝ) * (s.card - 1 : ℝ) := by
  have same : ∀ i ∈ s, row (adj (· < ·)) s i = s.erase i := by
    intro i _
    ext j
    simp only [row,mem_filter,adj,mem_erase]
    grind
  unfold total
  rw [two_mul]
  conv_lhs => rhs; rw [swap]
  rw [← sum_add_distrib]
  have one : ∀ i ∈ s, ((row (· < ·) s i).card : ℝ) +
      (row (flip (· < ·)) s i).card = (s.card : ℝ)-1 := by
    intro i hi
    rw [split (fun h => h),same i hi,card_erase_of_mem hi,
      Nat.cast_sub (card_pos.mpr ⟨i,hi⟩),Nat.cast_one]
  rw [sum_congr rfl one,sum_const,nsmul_eq_mul]

theorem quarter (s : Finset ℕ) :
    4 * total G.H s ≤ (s.card : ℝ)^2 := by
  rcases s.eq_empty_or_nonempty with e|pos
  · simp [total,e]
  obtain ⟨z,_,hz⟩ := s.exists_max_image (fun i => (row (adj G.H) s i).card) pos
  let A := row (adj G.H) s z
  let C := s \ A
  have sub : A ⊆ s := filter_subset _ _
  have back : ∀ i ∈ A, row G.H s i = row G.H C i := by
    intro i hi
    ext j
    simp only [row,C,mem_sdiff,mem_filter]
    have notBoth : G.H i j → j ∉ A := fun e hj =>
      triangle G (mem_filter.mp hi).2 (mem_filter.mp hj).2 e
    exact ⟨fun h => ⟨⟨h.1,notBoth h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  have cover : total G.H s ≤ (C.card : ℝ) * A.card := by
    unfold total
    rw [← sum_sdiff sub]
    have part : (∑ i ∈ A, ((row G.H s i).card : ℝ)) =
        ∑ i ∈ C, ((row (flip G.H) A i).card : ℝ) := by
      rw [← swap G.H A C]
      exact sum_congr rfl fun i h => by rw [back i h]
    rw [part, ← sum_add_distrib,← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ ?_
    intro i hi
    have h := hz i (mem_sdiff.mp hi).1
    have bound : (row (flip G.H) A i).card ≤ (row (flip G.H) s i).card :=
      card_le_card (filter_subset_filter _ sub)
    apply le_trans (add_le_add le_rfl (Nat.cast_le.mpr bound))
    rw [split (ordered G)]
    exact Nat.cast_le.mpr h
  have ct : (C.card : ℝ) = s.card - (A.card : ℝ) := by
    rw [show C = s \ A from rfl, card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]
  rw [ct] at cover
  nlinarith [sq_nonneg ((s.card : ℝ)-2*A.card)]

theorem initial (s : Finset ℕ) (d : ℕ) (lim : 2*d ≤ s.card)
    (bound : ∀ i ∈ s, (row G.H s i).card ≤ d) :
    total G.H s ≤ (d:ℝ) * ((s.card:ℝ)-d) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases eq : 2*d = s.card
    · have hn : (s.card : ℝ) = 2*d := by exact_mod_cast eq.symm
      nlinarith [quarter G s]
    have pos : s.Nonempty := card_pos.mp (by omega)
    let a := s.min' pos
    have ha : a ∈ s := min'_mem _ _
    let t := s.erase a
    have nt : t.card = s.card - 1 := card_erase_of_mem ha
    have no : ∀ i ∈ t, row G.H t i = row G.H s i := by
      intro i hi
      have w : a ≤ i := min'_le s i (mem_erase.mp hi).2
      ext j
      simp only [row,t,mem_filter,mem_erase]
      exact ⟨fun p => ⟨p.1.2,p.2⟩,
        fun p => ⟨⟨(lt_of_le_of_lt w (ordered G p.2)).ne',p.1⟩,p.2⟩⟩
    have sub : ∀ i ∈ t, (row G.H t i).card ≤ d := by
      intro i hi
      rw [no i hi]
      exact bound i (mem_erase.mp hi).2
    have small := ih t (erase_ssubset ha) (by omega) sub
    have decomp : total G.H s = (row G.H s a).card + total G.H t := by
      unfold total
      rw [← add_sum_erase _ _ ha]
      exact congrArg (_ + ·) (sum_congr rfl fun i hi => by rw [no i hi])
    have card : (t.card:ℝ) = (s.card:ℝ)-1 := by
      rw [nt,Nat.cast_sub (card_pos.mpr pos),Nat.cast_one]
    rw [card] at small
    rw [decomp]
    linarith [show ((row G.H s a).card:ℝ) ≤ d from Nat.cast_le.mpr (bound a ha)]

theorem mem {i j : ℕ} {R : Rel} {s : Finset ℕ} :
    j ∈ row R s i ↔ j ∈ s ∧ R i j := mem_filter

theorem mono {s t : Finset ℕ} {R : Rel} {i : ℕ} (sub : s ⊆ t) :
    row R s i ⊆ row R t i := filter_subset_filter _ sub

theorem spare (s : Finset ℕ) (z : ℕ) :
    2 * total G.P s ≤ (s.card:ℝ)^2 - ((row G.H s z).card:ℝ)^2 := by
  let A := row G.H s z
  have sub : A ⊆ s := filter_subset _ _
  have omitted : total G.P s + total (· < ·) A ≤ total (· < ·) s := by
    unfold total
    have same : ∑ i ∈ A, ((row (· < ·) A i).card:ℝ) =
        ∑ i ∈ s, if i ∈ A then ((row (· < ·) A i).card:ℝ) else 0 := by
      rw [←sum_filter, filter_mem_eq_inter, inter_eq_right.mpr sub]
    rw [same,← sum_add_distrib]
    refine sum_le_sum ?_
    intro i _
    have first : row G.P s i ⊆ row (· < ·) s i := fun j h =>
      mem.mpr ⟨(mem.mp h).1,G.forward (mem.mp h).2⟩
    split_ifs with hi
    · have dis : Disjoint (row G.P s i) (row (· < ·) A i) := by
        refine disjoint_left.mpr fun j hx hy => ?_
        exact G.gap (mem.mp hi).2 (mem.mp (mem.mp hy).1).2
          (mem.mp hx).2
      rw [← Nat.cast_add,← card_union_of_disjoint dis]
      exact Nat.cast_le.mpr (card_le_card (union_subset first (mono sub)))
    · rw [add_zero]
      exact Nat.cast_le.mpr (card_le_card first)
  change 2 * total G.P s ≤ _ - (A.card:ℝ)^2
  nlinarith [half A,half s,show (A.card:ℝ) ≤ s.card from Nat.cast_le.mpr (card_le_card sub)]

theorem price {w v n t h p : ℝ} (hv : 0 ≤ v) (hw : v < w)
    (hh : h ≤ t*(n-t)) (hp : 2*p ≤ n^2-t^2) :
    v*p + (w-v)*h ≤ w^2*n^2/(4*w-2*v) := by
  have den : 0 < 4*w-2*v := by linarith
  apply le_trans (b := v*((n^2-t^2)/2)+(w-v)*(t*(n-t)))
  · exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) hv)
      (mul_le_mul_of_nonneg_left hh (by linarith))
  rw [le_div_iff₀ den]
  nlinarith only [sq_nonneg ((2*w-v)*t-(w-v)*n)]

/-- The number of bits allowed by a board, with cost w on every
heavy pair, v on each other positive pair and zero elsewhere. -/
theorem capacity (s : Finset ℕ) {w v : ℝ} (hv : 0 ≤ v) (hw : v < w) :
    v * total G.P s + (w-v)*total G.H s ≤ w^2*(s.card:ℝ)^2/(4*w-2*v) := by
  rcases s.eq_empty_or_nonempty with e|pos
  · simp [total,e]
  obtain ⟨z,_,hz⟩ := s.exists_max_image (fun i => (row G.H s i).card) pos
  let d := (row G.H s z).card
  have up := spare G s z
  by_cases small : 2*d ≤ s.card
  · exact price hv hw (initial G s d small hz) up
  apply price hv hw (t := (s.card:ℝ)/2)
  · nlinarith [quarter G s]
  · have large : (s.card:ℝ) ≤ 2*d := by exact_mod_cast (le_of_not_ge small)
    change 2 * total G.P s ≤ (s.card:ℝ)^2 - (d:ℝ)^2 at up
    nlinarith [show 0 ≤ (s.card:ℝ) by positivity]

#print axioms ordered
#print axioms mem
#print axioms mono
#print axioms triangle
#print axioms swap
#print axioms split
#print axioms half
#print axioms quarter
#print axioms initial
#print axioms spare
#print axioms price
#print axioms capacity
end RingLab.LineCapacity
