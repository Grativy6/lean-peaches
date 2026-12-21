import EarliestView
import RepeatWord

/- If two different rings look unchanged by some rotations, how
   many positions must differ? A period of one that is absent in
   the other forces a separate mismatch in every translated pair. -/
namespace RingDistance
open RingJob Selection Alias Finset
variable {h : ℕ} [NeZero h] {x y : Word h}

def errors (x y : Word h) := univ.filter (fun i => x i ≠ y i)
def distance (x y : Word h) := (errors x y).card

omit [NeZero h] in
theorem miss {i} : i∈errors x y ↔ x i≠y i := by simp [errors]

omit [NeZero h] in
/-- Suppose t preserves y but not x. For each symmetry s of x,
    at least one of positions i+s and i+t+s is a mismatch. Choices
    from different s cannot collide, since x separates both sides. -/
theorem separate {t} (p : t∈sym y) (q : t∉sym x) :
    (sym x).card ≤ distance x y := by
  have ne : move x t≠x := fun e => q (fixes.mpr e)
  obtain ⟨i,hit⟩ := Function.ne_iff.mp ne
  change x (t+i)≠x i at hit
  let choose := fun s => if x (s+i) ≠ y (s+i) then s+i else s+(t+i)
  have into : (sym x).image choose ⊆ errors x y := by
    apply image_subset_iff.mpr
    intro s g
    rw [miss]
    unfold choose
    split
    · assumption
    rename_i no
    have first : x (s+i)=x i := congrFun (fixes.mp g) i
    have last : x (s+(t+i))=x (t+i) := congrFun (fixes.mp g) (t+i)
    have next : y (s+(t+i))=y (s+i) := by
      rw [add_left_comm]
      exact congrFun (fixes.mp p) _
    exact fun e => hit (last.symm.trans (e.trans (next.trans
      ((Classical.not_not.mp no).symm.trans first))))
  have inj : Set.InjOn choose ↑(sym x) := by
    intro a u b v eq
    have aa : x (a+i)=x i := congrFun (fixes.mp u) i
    have bb : x (b+i)=x i := congrFun (fixes.mp v) i
    have cc : x (a+(t+i))=x (t+i) := congrFun (fixes.mp u) (t+i)
    have dd : x (b+(t+i))=x (t+i) := congrFun (fixes.mp v) (t+i)
    unfold choose at eq
    split at eq <;> split at eq
    · exact add_right_cancel eq
    · exact (hit (dd.symm.trans ((congrArg x eq).symm.trans aa))).elim
    · exact (hit (cc.symm.trans ((congrArg x eq).trans bb))).elim
    exact add_right_cancel eq
  have v := card_le_card into
  rw [card_image_iff.mpr inj] at v
  exact v

omit [NeZero h] in
theorem inherited (p : sym y ⊆ sym x) (ne : x ≠ y) :
    (sym y).card ≤ distance x y := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp ne
  have sub : (sym y).image (· + i) ⊆ errors x y := by
    apply image_subset_iff.mpr
    intro s m
    exact miss.mpr (fun e => h ((congrFun (fixes.mp (p m)) i).symm.trans
      (e.trans (congrFun (fixes.mp m) i))))
  have g := card_le_card sub
  rw [card_image_of_injective _ (add_left_injective i)] at g
  exact g

omit [NeZero h] in
theorem lower (ne : x ≠ y) :
    min (sym x).card (sym y).card ≤ distance x y := by
  by_cases sub : sym y ⊆ sym x
  · exact (min_le_right _ _).trans (inherited sub ne)
  obtain ⟨t,l,u⟩ := not_subset.mp sub
  exact (min_le_left _ _).trans (separate l u)

theorem at_least_two (p : ¬free x) : 2≤(sym x).card := by
  have l := card_pos.mpr (show (sym x).Nonempty from ⟨0,origin _⟩)
  have u := mt (free_iff x).mpr p
  omega

theorem one_bit (ne : x ≠ y) (l : distance x y ≤ 1) : free x ∨ free y := by
  by_contra! fail
  have a := at_least_two fail.1
  have b := at_least_two fail.2
  have := lower ne
  omega

end RingDistance
