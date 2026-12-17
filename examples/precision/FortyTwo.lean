import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The arrows are measured in units of 1/36. The third arrow is
always 16 times the third unit vector. Its step count is unrestricted.
Count the actual subgroup of integral step triples in ℤ³. -/
namespace FortyTwo
open Matrix

abbrev Steps := ℤ × ℤ × ℤ

def lands (M : Matrix (Fin 2) (Fin 2) ℤ) (a b c : ℤ) : Prop :=
  36 ∣ M 0 0*a + M 0 1*b ∧ 36 ∣ M 1 0*a + M 1 1*b ∧ 36 ∣ 576*c

def price (M : Matrix (Fin 2) (Fin 2) ℤ) (cost : ℕ) : Prop :=
  ∃ K : AddSubgroup Steps, K.index = cost ∧ ∀ a b c, (a,b,c) ∈ K ↔ lands M a b c

theorem count (M : Matrix (Fin 2) (Fin 2) ℤ) (m n : ℕ) [NeZero m] [NeZero n]
    (h : ∀ a b c, lands M a b c ↔ (m:ℤ) ∣ a ∧ (n:ℤ) ∣ b) :
    price M (m*n) := by
  let f : Steps →+ ZMod m × ZMod n :=
    { toFun := fun v => (v.1,v.2.1)
      map_zero' := by simp
      map_add' := by intros; simp }
  have onto : Function.Surjective f := by
    rintro ⟨x,y⟩
    exact ⟨(x.val,y.val,0),by simp [f]⟩
  refine ⟨f.ker,?_,fun a b c => ?_⟩
  · rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr onto,AddSubgroup.card_top,
      Nat.card_eq_fintype_card,Fintype.card_prod,ZMod.card,ZMod.card]
  rw [AddMonoidHom.mem_ker,h]
  change ((a:ZMod m),(b:ZMod n)) = (0,0) ↔ _
  rw [Prod.mk.injEq,ZMod.intCast_zmod_eq_zero_iff_dvd,ZMod.intCast_zmod_eq_zero_iff_dvd]

def original : Matrix (Fin 2) (Fin 2) ℤ := !![9,0;0,9]
def moved : Matrix (Fin 2) (Fin 2) ℤ := !![9,3;0,9]
def mix (u v : ℤ) := !![0,3*u+v;0,3*v]

theorem change :
    original.map (Int.cast : ℤ → ℚ) * transvection 0 1 (3:ℚ)⁻¹ =
      moved.map (Int.cast : ℤ → ℚ) ∧
    original.det*16 = 36^2 ∧ moved.det*16 = 36^2 := by
  refine ⟨?_,by norm_num [original,det_fin_two],by norm_num [moved,det_fin_two]⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [original,moved,Matrix.mul_apply,Fin.sum_univ_two,transvection,
      Matrix.one_apply,Matrix.single_apply]

/-- Keep one combination (u/3)A + (v/3)B' in the second slot.
The same correction (a,b,c) ↦ (a,36b,c) works for every u,v. -/
theorem one_matrix (u v a b c : ℤ) : lands (mix u v) a (36*b) c := by
  norm_num [lands,mix]
  exact ⟨⟨(3*u+v)*b,by ring⟩,⟨3*v*b,by ring⟩,⟨16*c,by ring⟩⟩

theorem ledger :
    price original 16 ∧ price (mix 1 0) 12 ∧ price (mix 0 3) 12 ∧
    price (mix 0 1) 36 ∧ price moved 48 := by
  refine ⟨count _ 4 4 ?_,count _ 1 12 ?_,count _ 1 12 ?_,count _ 1 36 ?_,count _ 4 12 ?_⟩
  all_goals
    intro a b c
    norm_num [lands,original,moved,mix]
  all_goals omega

def integerMove : Matrix (Fin 2) (Fin 2) ℤ := !![9,9;0,9]

theorem control :
    original * transvection 0 1 (1:ℤ) = integerMove ∧
    price integerMove 16 ∧ integerMove.det*16 = 36^2 := by
  refine ⟨?_,count _ 4 4 ?_,by norm_num [integerMove,det_fin_two]⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [original,integerMove,Matrix.mul_apply,Fin.sum_univ_two,transvection,
        Matrix.one_apply,Matrix.single_apply]
  intro a b c
  norm_num [lands,integerMove]
  omega

def wholeMix (u v : ℤ) := !![0,3*u+3*v;0,3*v]

theorem whole_matrix (u v a b c : ℤ) :
    lands (wholeMix u v) a (12*b) c ∧ price (wholeMix 0 1) 12 := by
  constructor
  · norm_num [lands,wholeMix]
    exact ⟨⟨(u+v)*b,by ring⟩,⟨v*b,by ring⟩,⟨16*c,by ring⟩⟩
  apply count _ 1 12
  intro i j l
  norm_num [lands,wholeMix]
  omega

#print axioms ledger
#print axioms control
#print axioms whole_matrix
#print axioms change
#print axioms one_matrix
end FortyTwo
