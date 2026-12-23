import ParityLogic
import LinearDisk

noncomputable section
namespace Stripes.Parity
open Polynomial Finset Window.Settling Window.Roots
open scoped Classical

def Thin (P : ℤ[X]) (n : ℕ) := ∀ a < 2^n, degree2 (onDisk a n P) ≤ 1

/-- When a disk retains degree two or more, its centre is
    simultaneously close to a zero of P and a zero of P'. -/
theorem double_price {P : ℤ[X]} {a d : ℕ} (big : 2 ≤ degree2 (onDisk a d P)) :
    (2:ℤ)^d ∣ P.eval (a:ℤ) ∧ (2:ℤ)^d ∣ P.derivative.eval (a:ℤ) := by
  have nz : onDisk a d P ≠ 0 := by
    intro bad
    rw [bad,degree2_zero] at big
    omega
  let m := degree2 (onDisk a d P)
  obtain ⟨v,Q,eq,unit,deg⟩ := degree2_spec nz
  have lb : d+d ≤ v := by
    by_contra! lt
    have high : (2:ℤ)^(v+1) ∣ (onDisk a d P).coeff m := by
      rw [onDisk_coeff,← pow_mul]
      have le : d*2 ≤ d*m := Nat.mul_le_mul_left _ big
      rw [mul_two] at le
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
    rw [eq,coeff_C_mul,pow_succ,mul_dvd_mul_iff_left (by simp : (2:ℤ)^v ≠ 0)] at high
    exact leading_unit unit deg high
  have all (i : ℕ) : (2:ℤ)^(d+d) ∣ (onDisk a d P).coeff i := by
    rw [eq,coeff_C_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ lb) _
  have val := all 0
  have slope := all 1
  rw [onDisk_coeff,taylor_coeff_zero,pow_zero,mul_one] at val
  rw [onDisk_coeff,taylor_coeff_one,pow_one,pow_add,
    mul_dvd_mul_iff_right (by simp : (2:ℤ)^d ≠ 0)] at slope
  exact ⟨dvd_trans (pow_dvd_pow _ (by omega)) val,slope⟩

/-- Compactness gives one finite separating level if the polynomial
    has no multiple binary root. -/
theorem eventually_thin {P : ℤ[X]}
    (simple : ∀ z : D, aeval z P = 0 → aeval z P.derivative ≠ 0) :
    ∃ n, Thin P n := by
  by_contra absent
  let S (n : ℕ) := {z : D | view n (aeval z P) = view n 0 ∧
    view n (aeval z P.derivative) = view n 0}
  have closed (n : ℕ) : IsClosed (S n) :=
    (visible (f:=fun z : D => aeval z P) P.continuous_aeval 0 n).inter
      (visible (f:=fun z : D => aeval z P.derivative) P.derivative.continuous_aeval 0 n)
  have chain (n : ℕ) : S (n+1) ⊆ S n :=
    fun _ h => ⟨coarsen (Nat.le_succ n) h.1,coarsen (Nat.le_succ n) h.2⟩
  have each (n : ℕ) : (S n).Nonempty := by
    have no : ¬Thin P n := fun ok => absent ⟨n,ok⟩
    unfold Thin at no
    push Not at no
    obtain ⟨a,_,lt⟩ := no
    obtain ⟨v,s⟩ := double_price lt
    have send (f : ℤ[X]) (dv : (2:ℤ)^n ∣ f.eval (a:ℤ)) :
        view n (aeval (a:D) f) = view n 0 := by
      have at_a : aeval (a:D) f = ((f.eval (a:ℤ):ℤ):D) := by
        rw [aeval_def,← eval_map];simp
      rw [at_a,map_zero,view_dvd]
      exact dv
    exact ⟨(a:D),send _ v,send _ s⟩
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S chain each (closed 0).isCompact closed
  exact simple z (PadicInt.ext_of_toZModPow.mp (fun n => (Set.mem_iInter.mp hz n).1))
    (PadicInt.ext_of_toZModPow.mp (fun n => (Set.mem_iInter.mp hz n).2))

theorem exact_step (P : ℤ[X]) :
    (points P).card = (points (onDisk 0 1 P)).card + (points (onDisk 1 1 P)).card := by
  apply le_antisymm (count_step P)
  by_cases zero : P=0
  · simp [zero,onDisk,points]
  let group (i : ℕ) := (points (onDisk i 1 P)).image (fun y => (i:D)+2*y)
  have size (i : ℕ) : (group i).card = (points (onDisk i 1 P)).card :=
    card_image_of_injective _ fun _ _ h => mul_left_cancel₀ (by simp : (2:D) ≠ 0)
      (add_left_cancel h)
  have inside (i : ℕ) : group i ⊆ points P := by
    intro z hz
    obtain ⟨y,hit,rfl⟩ := mem_image.mp hz
    rw [points,Multiset.mem_toFinset,mem_roots (mapped_ne zero),IsRoot]
    rw [points,Multiset.mem_toFinset,mem_roots (mapped_ne (disk_nonzero zero _ _)),
      IsRoot,onDisk,map_comp,eval_comp] at hit
    simpa [up] using hit
  have apart : Disjoint (group 0) (group 1) := by
    apply disjoint_left.mpr
    intro z l r
    obtain ⟨x,_,ex⟩ := mem_image.mp l
    obtain ⟨y,_,ey⟩ := mem_image.mp r
    have clash := congrArg (PadicInt.toZMod (p:=2)) (ex.trans ey.symm)
    have z2 : (2 : ZMod 2) = 0 := by decide
    simp only [map_add,map_zero,map_one,map_mul,map_ofNat,Nat.cast_zero,Nat.cast_one,
      z2,zero_mul,add_zero] at clash
    exact zero_ne_one clash
  rw [←size,←size,←card_union_of_disjoint apart]
  exact card_le_card (union_subset (inside _) (inside _))

theorem exact_at_one {P : ℤ[X]} (low : degree2 P ≤ 1) : (points P).card = degree2 P := by
  have upper := count_bound P
  by_cases nz : degree2 P=1
  · obtain ⟨z,hit⟩ := Tree.linear_root nz
    have ne : P ≠ 0 := fun e => by rw [e,degree2_zero] at nz; contradiction
    have mem : z ∈ points P := by
      rw [points,Multiset.mem_toFinset,mem_roots (mapped_ne ne),IsRoot]
      exact hit
    have pos := card_pos.mpr ⟨z,mem⟩
    omega
  · omega

end Stripes.Parity
