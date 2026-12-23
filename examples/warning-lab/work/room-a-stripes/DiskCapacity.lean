import Split
import Mathlib.NumberTheory.Padics.RingHoms

noncomputable section
namespace Stripes
open Polynomial
open scoped Classical

abbrev D := ℤ_[2]
abbrev up : ℤ →+* D := Int.castRingHom D
def points (P : ℤ[X]) := (P.map up).roots.toFinset

/-- Linear factors survive reduction. The degree of their product
    survives even when several different 2-adic roots coalesce. -/
theorem count_bound (P : ℤ[X]) : (points P).card ≤ degree2 P := by
  by_cases ne : P=0
  · simp [points,ne]
  obtain ⟨v,f,eq,nz,h⟩ := degree2_spec ne
  have dv := Polynomial.map_dvd (PadicInt.toZMod (p:=2))
    (prod_multiset_X_sub_C_dvd (f.map up))
  rw [map_map,RingHom.ext_int ((PadicInt.toZMod (p:=2)).comp up) red,
    Polynomial.map_multiset_prod] at dv
  have deg := natDegree_le_of_dvd dv nz
  have eqn : (Multiset.map (Polynomial.map (PadicInt.toZMod (p:=2)))
      (Multiset.map (fun a => X - C a) (f.map up).roots)) =
      (Multiset.map (fun a => X - C a) ((f.map up).roots.map (PadicInt.toZMod (p:=2)))) := by
    simp only [Multiset.map_map,Function.comp_def,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  rw [eqn,natDegree_multiset_prod_X_sub_C_eq_card,Multiset.card_map,h] at deg
  have same : (P.map up).roots=(f.map up).roots := by
    rw [eq,Polynomial.map_mul,Polynomial.map_C,roots_C_mul]
    simp [up]
  rw [points,same]
  exact (Multiset.toFinset_card_le _).trans deg

theorem disk_nonzero {P : ℤ[X]} (ne : P ≠ 0) (a d : ℕ) : onDisk a d P ≠ 0 := by
  intro zero
  have h : taylor (a:ℤ) P=0 := by
    ext i
    have c := onDisk_coeff P a d i
    rw [zero,coeff_zero] at c
    rw [coeff_zero]
    exact (mul_eq_zero.mp c.symm).resolve_right (by simp)
  have shift := congrArg (fun Q : ℤ[X] => Q.comp (X-C (a:ℤ))) h
  simp only [taylor_apply,comp_assoc,add_comp,C_comp,X_comp,sub_add_cancel,comp_X,zero_comp] at shift
  exact ne shift

theorem parity (z : D) : ∃ a : ℕ, a < 2 ∧ ∃ y : D, z=(a:D)+2*y := by
  let c := PadicInt.toZModPow (p:=2) 1
  let a := (c z).val
  have low : a < 2 := by simpa [a] using ZMod.val_lt (c z)
  have mem : z-(a:D) ∈ RingHom.ker c := by
    rw [RingHom.mem_ker,map_sub,map_natCast,sub_eq_zero]
    exact (ZMod.natCast_zmod_val _).symm
  rw [show c=PadicInt.toZModPow (p:=2) 1 from rfl,
    PadicInt.ker_toZModPow,Ideal.mem_span_singleton,pow_one] at mem
  obtain ⟨y,eq⟩ := mem
  exact ⟨a,low,y,sub_eq_iff_eq_add'.mp (by simpa using eq)⟩

theorem mapped_ne {P : ℤ[X]} (h : P ≠ 0) : P.map up ≠ 0 := by
  intro e
  exact h (Polynomial.map_injective up (by exact Int.cast_injective) (e.trans (Polynomial.map_zero up).symm))

theorem at_child {P : ℤ[X]} (ne : P ≠ 0) {a : ℕ} {y : D}
    (mem : (a:D)+2*y ∈ points P) : y ∈ points (onDisk a 1 P) := by
  rw [points,Multiset.mem_toFinset,mem_roots (mapped_ne ne),IsRoot] at mem
  rw [points,Multiset.mem_toFinset,mem_roots (mapped_ne (disk_nonzero ne _ _)),IsRoot,onDisk,
      map_comp,eval_comp]
  simpa [up] using mem

theorem count_step (P : ℤ[X]) :
    (points P).card ≤ (points (onDisk 0 1 P)).card + (points (onDisk 1 1 P)).card := by
  by_cases h : P=0
  · simp [h,points]
  let group (a : ℕ) := (points (onDisk a 1 P)).image (fun y => (a:D)+2*y)
  have cover : points P ⊆ group 0 ∪ group 1 := by
    intro x hx
    obtain ⟨a,low,y,rfl⟩ := parity x
    have g : (a:D)+2*y ∈ group a := Finset.mem_image.mpr ⟨y,at_child h hx,rfl⟩
    rcases (show a=0 ∨ a=1 by omega) with rfl|rfl
    · exact Finset.mem_union_left _ g
    · exact Finset.mem_union_right _ g
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le))

def gap (P : ℤ[X]) := degree2 P - (points P).card

theorem gap_step (P : ℤ[X]) :
    gap (onDisk 0 1 P) + gap (onDisk 1 1 P) ≤ gap P := by
  unfold gap
  have a := count_bound (onDisk 0 1 P)
  have b := count_bound (onDisk 1 1 P)
  have c := count_step P
  have d := split_step P
  omega

theorem local_loss (P : ℤ[X]) (m : ℕ)
    (loss : degree2 (onDisk 0 1 P) + degree2 (onDisk 1 1 P) + m ≤ degree2 P) :
    m ≤ gap P := by
  unfold gap
  have a := count_bound (onDisk 0 1 P)
  have b := count_bound (onDisk 1 1 P)
  have c := count_step P
  omega

theorem along (P : ℤ[X]) (a d : ℕ) (low : a<2^d) : gap (onDisk a d P) ≤ gap P := by
  induction d generalizing a with
  | zero =>
    have : a=0 := by simp at low;exact low
    simp [this,onDisk]
  | succ d ih =>
    rw [pow_succ] at low
    by_cases h : a<2^d
    · have z := gap_step (onDisk a d P)
      rw [nesting,nesting] at z
      simp only [mul_zero,add_zero,mul_one] at z
      have y := ih a h
      omega
    · let n := a-2^d
      have l : n<2^d := by unfold n;omega
      have z := gap_step (onDisk n d P)
      rw [nesting,nesting] at z
      simp only [mul_zero,add_zero,mul_one,show n+2^d=a by unfold n;omega] at z
      have y := ih n l
      omega

end Stripes
