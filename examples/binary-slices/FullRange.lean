import Spectrum

/-! Two finite sets of readings that both fill the same spacing bound
must agree point for point, regardless of the order of measurement. -/
namespace BinarySlices
open Finset

def spaced (A : Finset ℝ) (d : ℝ) :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x+d ≤ y ∨ y+d ≤ x

def packed (A : Finset ℝ) (d a b : ℝ) :=
  spaced A d ∧ (∀ x ∈ A, a ≤ x ∧ x ≤ b) ∧ b-a = (A.card - (1 : ℝ))*d

variable {A B : Finset ℝ} {d a b : ℝ}

theorem take_first (pos : 0 < d) (live : A.Nonempty) (h : packed A d a b) :
    a ∈ A ∧ packed (A.erase a) d (a+d) b := by
  obtain ⟨x,hx,low⟩ := exists_min_image A id live
  obtain ⟨sep,bounds,eq⟩ := h
  have wall := width id A d x b live sep low (fun i hi => (bounds _ hi).2)
  have e : a = x := by linarith [(bounds x hx).1]
  subst x
  have num : ((A.erase a).card : ℝ) + 1 = A.card := by exact_mod_cast card_erase_add_one hx
  refine ⟨hx,fun i hi j hj => sep _ (mem_of_mem_erase hi) _ (mem_of_mem_erase hj),?_,?_⟩
  · intro i hi
    obtain ⟨ne,mem⟩ := mem_erase.mp hi
    obtain ⟨l,u⟩ := bounds _ mem
    exact ⟨(sep i mem a hx ne).resolve_left (by linarith),u⟩
  rw [←num] at eq
  linarith

theorem same_packing (pos : 0 < d) (left : packed A d a b)
    (right : packed B d a b) (size : A.card = B.card) : A = B := by
  induction A using Finset.strongInductionOn generalizing a B with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with nil|live
    · subst A
      exact (card_eq_zero.mp size.symm).symm
    have also : B.Nonempty := card_pos.mp ((card_pos.mpr live).trans_eq size)
    obtain ⟨ha,x⟩ := take_first pos live left
    obtain ⟨hb,y⟩ := take_first pos also right
    have sz : (A.erase a).card = (B.erase a).card := by
      rw [card_erase_of_mem ha,card_erase_of_mem hb,size]
    have eq := ih _ (erase_ssubset ha) x y sz
    exact (insert_erase ha).symm.trans ((congrArg (insert a) eq).trans (insert_erase hb))

variable {V : Type} {S : Finset V} {w : V → ℝ}

theorem sums_count (pos : 0 < d) (h : apart w S d) :
    (spectrum w S).card = 2^S.card := by
  rw [spectrum,card_image_of_injOn (distinct pos h),card_powerset]

theorem sums_spaced (h : apart w S d) : spaced (spectrum w S) d := by
  intro x hx y hy ne
  obtain ⟨P,hp,rfl⟩ := attained.mp hx
  obtain ⟨Q,hq,rfl⟩ := attained.mp hy
  exact h _ hp _ hq (fun e => ne (congrArg _ e))

end BinarySlices
