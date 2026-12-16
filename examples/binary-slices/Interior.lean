import FullRange

namespace BinarySlices
open Finset

noncomputable def middle {V : Type} (w : V → ℝ) (S : Finset V) :=
  ((spectrum w S).erase 0).erase (mass w S)

variable {V U : Type} {w : V → ℝ} {v : U → ℝ}
  {S : Finset V} {T : Finset U} {d : ℝ}

theorem ends (w : V → ℝ) (S : Finset V) :
    (0 : ℝ) ∈ spectrum w S ∧ mass w S ∈ spectrum w S :=
  ⟨attained.mpr ⟨∅,empty_subset _,by simp [mass]⟩,attained.mpr ⟨S,Subset.refl _,rfl⟩⟩

theorem recover_ends (nonzero : mass w S ≠ 0) :
    spectrum w S = insert 0 (insert (mass w S) (middle w S)) := by
  have a := ends w S
  rw [middle,insert_erase (mem_erase.mpr ⟨nonzero,a.2⟩),insert_erase a.1]

theorem mid_count (pos : 0 < d) (h : apart w S d) (nonzero : mass w S ≠ 0) :
    (middle w S).card + 2 = 2^S.card := by
  have a := ends w S
  have hi : mass w S ∈ (spectrum w S).erase 0 := mem_erase.mpr ⟨nonzero,a.2⟩
  rw [←sums_count pos h]
  exact (congrArg (· + 1) (card_erase_add_one hi)).trans (card_erase_add_one a.1)

theorem big_sum (pos : 0 < d) (floor : ∀ i ∈ S, 2*d ≤ w i)
    {A : Finset V} (sub : A ⊆ S) (live : A.Nonempty) : 2*d ≤ mass w A := by
  obtain ⟨i,hi⟩ := live
  exact (floor i (sub hi)).trans (single_le_sum (f:=w)
    (fun x h => by linarith [floor _ (sub h)]) hi)

theorem nonzero_total (S : Finset V) (pos : 0 < d)
    (eq : mass w S = ((2:ℝ)^S.card + 1)*d) : mass w S ≠ 0 := by
  rw [eq]
  exact (mul_pos (add_pos (pow_pos (by norm_num) _) one_pos) pos).ne'

theorem full_middle (pos : 0 < d) (h : apart w S d)
    (floor : ∀ i ∈ S, 2*d ≤ w i) (eq : mass w S = ((2:ℝ)^S.card + 1)*d) :
    packed (middle w S) d (2*d) (mass w S-2*d) := by
  classical
  have sub : middle w S ⊆ spectrum w S := (erase_subset ..).trans (erase_subset ..)
  refine ⟨fun x hx y hy => sums_spaced h x (sub hx) y (sub hy),?_,?_⟩
  · intro x hx
    have both := hx
    simp only [middle,mem_erase] at both
    obtain ⟨A,ha,rfl⟩ := attained.mp (sub hx)
    have live : A.Nonempty := ne_empty_iff_nonempty.mp fun nil =>
      both.2.1 (by simp [nil,mass])
    have rest : (S \ A).Nonempty := sdiff_nonempty.mpr fun back =>
      both.1 (congrArg _ (Subset.antisymm ha back))
    refine ⟨big_sum pos floor ha live,?_⟩
    have split : mass w (S \ A) + mass w A = mass w S := sum_sdiff ha
    linarith [big_sum pos floor sdiff_subset rest]
  · have card : ((middle w S).card : ℝ) + 2 = 2^S.card := by
      exact_mod_cast mid_count pos h (nonzero_total S pos eq)
    rw [eq,←card]
    ring

theorem compare_full (pos : 0 < d)
    (h : apart w S d) (floor : ∀ i ∈ S, 2*d ≤ w i)
    (eq : mass w S = ((2:ℝ)^S.card+1)*d)
    (h' : apart v T d) (floor' : ∀ j ∈ T, 2*d ≤ v j)
    (eq' : mass v T = ((2:ℝ)^T.card+1)*d) (size : S.card = T.card) :
    S.image w = T.image v := by
  have nz := nonzero_total S pos eq
  have nz' := nonzero_total T pos eq'
  have c := mid_count pos h nz
  rw [size] at c
  have same := Nat.add_right_cancel (c.trans (mid_count pos h' nz').symm)
  have equal : mass w S = mass v T := by rw [eq,eq',size]
  have left := full_middle pos h floor eq
  rw [equal] at left
  have points := same_packing pos left (full_middle pos h' floor' eq') same
  exact recover_weights (fun i hi => by linarith [floor i hi]) pos h
    (fun j hj => by linarith [floor' j hj]) pos h'
    (by rw [recover_ends nz,recover_ends nz',points,equal])

end BinarySlices
