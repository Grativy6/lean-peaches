import Quadratic14
import Norm14

/- The two remaining roots can be handled together over the 2-adic
   integers. Work in the free algebra with basis 1, j and j^2=w. -/
noncomputable section
namespace Fourteen
open Polynomial Finset
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 8192

abbrev Pair (w : D) := QuadraticAlgebra D w 0
abbrev inc (w : D) := algebraMap D (Pair w)
def tip (w s : D) : Pair w := ⟨s,128⟩

instance allowPair (w : D) : Allows (Pair w) := by
  constructor
  simpa [inc,map_ofNat] using IsUnit.map (inc w) (Allows.unit (A:=D))

theorem see_map {R S : Type} [CommRing R] [CommRing S] [Allows R] [Allows S]
    (g : R →+* S) (x : R) (u : Poly) : g (see x u) = see (g x) u := by
  apply (Allows.unit (A:=S)).mul_right_inj.mp
  rw [unscale,←show g 945 = 945 from map_ofNat _ _,←map_mul,unscale]
  simp only [E.ev,map_add,map_mul,map_pow,map_intCast]

theorem tip_pair (w s : D) :
    (X-C (tip w s))*(X-C (star (tip w s))) =
    (X-C (inc w s))^2 - C (128^2*inc w w) := by
  have eq : tip w s + star (tip w s) = 2*inc w s := by
    rw [two_mul]
    ext <;> simp [tip,inc]
  have prod : tip w s * star (tip w s) = (inc w s)^2 - 128^2*inc w w := by
    rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    simp only [tip,QuadraticAlgebra.norm_def,inc,zero_mul,add_zero,
      map_sub,map_mul,map_ofNat]
    ring
  calc
    _ = X^2 - X * C (tip w s + star (tip w s)) + C (tip w s * star (tip w s)) := by
      rw [map_add,map_mul];ring
    _ = _ := by simp only [eq,prod,map_mul,map_sub,map_pow,map_ofNat];ring

def full (r : H → D) (w s : D) : I → Pair w :=
  Fin.cons (tip w s) (Fin.cons (star (tip w s)) (fun i : H => inc w (r i)))

structure LocalFrame (r : H → D) (w s : D) : Prop where
  residue : rz 2 w = 3
  split : Split (full r w s)
  roots : ∀ i, f (r i) = 0

theorem local_frame : ∃ (r : H → D) (w s : D), LocalFrame r w s ∧
    ∀ i, rz 4097 (r i) = (seed i : ZMod (2^4097)) := by
  obtain ⟨r,inj,roots,rep⟩ := ordinary_roots
  obtain ⟨a,b,hp⟩ := remaining r inj roots
  obtain ⟨s,w,hw,hs⟩ := finish_square r rep a b hp
  refine ⟨r,w,s,⟨hw,?_,roots⟩,rep⟩
  have e := congrArg (fun g : D[X] => g.map (inc w)) hs
  rw [Polynomial.map_map,show (inc w).comp (algebraMap ℤ D) = algebraMap ℤ (Pair w)
    from Subsingleton.elim _ _] at e
  unfold linearPart at e
  simp only [Polynomial.map_mul,Polynomial.map_prod,Polynomial.map_pow,
    Polynomial.map_sub,map_C,map_X,map_mul,map_pow,map_ofNat] at e
  unfold Split full I
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,e]
  simp only [Fin.cons_zero,Fin.cons_succ,←mul_assoc,tip_pair]
  rw [Polynomial.map_ofNat,mul_comm]
  simp only [map_mul,map_pow,map_ofNat]

theorem pair_norm {r : H → D} {w s : D} (h : LocalFrame r w s) (g : Poly) :
    (N g:D) = QuadraticAlgebra.norm (see (tip w s) g) * ∏ i, see (r i) g := by
  apply QuadraticAlgebra.algebraMap_inj (a:=w) (b:=(0:D)) |>.mp
  rw [map_intCast,prod_at _ h.split,map_mul,QuadraticAlgebra.algebraMap_norm_eq_mul_star,map_prod]
  have e : star (see (tip w s) g) = see (star (tip w s)) g :=
    see_map (starRingAut (R:=Pair w)).toRingHom _ _
  rw [e]
  unfold full I
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,←mul_assoc,see_map]

end Fourteen
