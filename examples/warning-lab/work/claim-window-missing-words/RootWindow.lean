import Buckets
import WordCriterion
import StripeOrigin

namespace Window.Missing
open Finset Polynomial Window.K Window.Roots Window.Settling Window.Block Stripes.Phase

noncomputable section
open scoped Classical

-- A root can be tested to any additional number of places.
-- Leave room for the exact power of two in the clearing factorial.
def fee (k : ℕ) := k.factorial.factorization 2

theorem clearing (k x d : ℕ) :
    2^(fee k+d) ∣ k.factorial*x ↔ 2^d ∣ x := by
  let u := k.factorial/2^fee k
  have cp : Nat.Coprime 2 u := Nat.coprime_ordCompl Nat.prime_two (Nat.factorial_ne_zero _)
  have eq : k.factorial*x=2^fee k*(u*x) := by
    rw [←mul_assoc,show 2^fee k*u=k.factorial from Nat.ordProj_mul_ordCompl_eq_self _ _]
  rw [eq,pow_add,Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos _)]
  exact ⟨(cp.pow_left d).dvd_of_dvd_mul_left,fun e => dvd_mul_of_dvd_right e _⟩

def locations (k L : ℕ) := (places k).image (fun z => (view L z).val)

theorem root_to_nat {k : ℕ} {z : D} (root : z∈places k) (j : ℕ) :
    2^j ∣ k.factorial*ways (view j z).val k := by
  let n := (view j z).val
  have atN : view j (n:D)=view j z := by rw [map_natCast];exact ZMod.natCast_zmod_val (view j z)
  have x : (binaryPolynomial k).eval z=0 :=
    (mem_roots (binary_monic k).ne_zero).mp (Multiset.mem_toFinset.mp root)
  have high : view j ((binaryPolynomial k).eval (n:D))=0 := by
    rw [←eval_map_apply,atN,eval_map_apply,x,map_zero]
  rw [eval_nat,view_dvd,cleared_at] at high
  exact_mod_cast high

theorem read_back {k L : ℕ} (d N : ℕ) : locations k L ⊆ support k L d N := by
  intro a mem
  obtain ⟨z,r,p⟩ := mem_image.mp mem
  let j := fee k+d+L
  let n := (view j z).val
  have q := root_to_nat r j
  have h : 2^d ∣ ways n k :=
    (clearing _ _ _).mp (dvd_trans (Nat.pow_dvd_pow _ (by unfold j;omega : fee k+d≤j)) q)
  have atN : view j (n:D)=view j z := by rw [map_natCast];exact ZMod.natCast_zmod_val (view j z)
  have l := coarsen (by unfold j;omega : L≤j) atN
  have addr : n%2^L=a := by rw [←p,←l,map_natCast,ZMod.val_natCast]
  rw [←addr]
  exact arbitrarily_late (p:=k) ((Nat.lt_two_pow_self).trans_le (by omega)) h _ _

-- The resultant bounds how many places the derivative can consume.
theorem slope_cost {k n : ℕ} (pos : 0<k)
    (v : (2:ℤ)^horizon k ∣ (cleared k).eval (n:ℤ)) :
    ¬ (2:ℤ)^horizon k ∣ (cleared k).derivative.eval (n:ℤ) := by
  intro h
  have e : Near k 0 (horizon k) n := by
    refine ⟨?_,h⟩
    simpa using v
  have no := near_divides pos e
  rw [cast_twos] at no
  exact (true_depth (Int.natAbs_pos.mpr (nonzero_test k))).2 no

end
end Window.Missing
