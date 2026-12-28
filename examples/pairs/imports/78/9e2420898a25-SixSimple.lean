import Mathlib.Analysis.Complex.Polynomial.Basic
import PhaseCount
import CountBoth
import Mathlib.NumberTheory.Padics.RingHoms

noncomputable section
namespace Six
open Polynomial Window.Settling Window.Roots Stripes.Phase

def g {R : Type} [CommRing R] (x : R) := (x*(x-1))^3+2*x+4
def test (R : Type) [CommRing R] : R[X] := g X

theorem no_real (x : ℝ) : 0<g x := by
  let z := x*(x-1)
  change 0<z^3+2*x+4
  by_cases neg : x ≤ -1
  · have ge : -2*x≤z := by unfold z;nlinarith
    have h : z≤z^3 := by nlinarith [mul_nonneg (show 0≤z by linarith) (show 0≤z^2-1 by nlinarith)]
    linarith
  · have low : -1≤z := by unfold z;nlinarith [sq_nonneg (2*x-1)]
    have h : -1≤z^3 := by
      nlinarith [mul_nonneg (show 0≤z+1 by linarith) (show 0≤z^2-z+1 by nlinarith [sq_nonneg (2*z-1)])]
    linarith

def a {R : Type} [CommRing R] (x : R) :=
  2027214 - 816813*x + 411390*x^2 - 283815*x^3 + 107550*x^4
def b {R : Type} [CommRing R] (x : R) :=
  111200 - 393588*x + 160833*x^2 - 87735*x^3 + 56265*x^4 - 17925*x^5

theorem bezout (R : Type) [CommRing R] :
    a X*test R+b X*(test R).derivative=(8331256 : R[X]) := by
  unfold a b test g
  simp only [derivative_add,derivative_sub,derivative_pow,derivative_mul,
    derivative_X,derivative_one,derivative_ofNat]
  norm_num
  rw [C_ofNat]
  ring

theorem simple : (test ℂ).Separable := by
  let h : ℂ[X] := C (8331256:ℂ)⁻¹
  refine ⟨h*a X,h*b X,?_⟩
  rw [mul_assoc,mul_assoc,←mul_add,bezout]
  unfold h
  rw [show (8331256:ℂ[X])=C (8331256:ℂ) by rw [C_ofNat],←map_mul,inv_mul_cancel₀ (by norm_num),map_one]

theorem degree {R : Type} [CommRing R] [Nontrivial R] : (test R).natDegree=6 := by
  unfold test g
  compute_degree!

open scoped Classical in
theorem six : (test ℂ).roots.toFinset.card=6 := by
  have sp := IsAlgClosed.splits (test ℂ)
  have ne : test ℂ≠0 := by intro z;have := degree (R:=ℂ);rw [z,natDegree_zero] at this;omega
  have nd := (nodup_roots_iff_of_splits ne sp).mpr simple
  rw [Multiset.toFinset_card_eq_card_iff_nodup.mpr nd,splits_iff_card_roots.mp sp,degree]

theorem nonreal (z : ℂ) (h : z∈(test ℂ).roots) : z.im≠0 := by
  have e := (mem_roots (by intro z;have := degree (R:=ℂ);rw [z,natDegree_zero] at this;omega : test ℂ≠0)).mp h
  intro i
  have same : z=(z.re:ℂ) := by apply Complex.ext <;> simp [i]
  have v : g z=0 := by
    unfold IsRoot test g at e
    simpa [g] using e
  rw [same] at v
  have q : ((g z.re:ℝ):ℂ)=0 := by push_cast [g]; exact v
  exact (no_real z.re).ne' (by exact_mod_cast q)

theorem true_even (n : ℕ) (z : ℂ) (h : z∈(overC (2*n)).roots) : z.im≠0 := by
  classical
  obtain ⟨s,c,ok⟩ := Stripes.Phase.pairs (2*n)
  have sub : s⊆(overC (2*n)).roots.toFinset := fun w hw => Stripes.Phase.is_root (ok _ hw).2
  have eq := Finset.eq_of_subset_of_card_le sub (by rw [distinct_complex];omega)
  rw [←Multiset.mem_toFinset,←eq] at h
  exact (ok z h).1

theorem same_mod_two : (cleared 6).map (Int.castRingHom (ZMod 2))=test (ZMod 2) := by
  have id : cleared 6 = test ℤ + 2*(358+221*X+152*X^2-37*X^3+26*X^4-3*X^5) := by
    norm_num [cleared,falling,test,g,C_ofNat]
    ring
  have two : (2 : (ZMod 2)[X])=0 := by
    rw [←C_ofNat,show (2:ZMod 2)=0 by decide,map_zero]
  rw [id,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_ofNat,two,zero_mul,add_zero]
  simp [test,g,Polynomial.map_ofNat]

theorem family_binary_count : (places 6).card=6 := by
  have checked : (Window.Census.forest 6 32 0).isSome=true ∧
      (Window.Rung.seeds 6 32).length=6 := by decide +kernel
  obtain ⟨c,h⟩ := Option.isSome_iff_exists.mp checked.1
  exact (exact_count (by decide : 0<6) h).symm.trans checked.2

end Six
