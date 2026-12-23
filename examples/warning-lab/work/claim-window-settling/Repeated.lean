import TwoStreams
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.GaussLemma

noncomputable section
namespace Window.Settling
open Polynomial

-- An actual exceptional zero forces a monic *integer* square factor.
-- IsIntegral comes from the monic cleared polynomial itself.
theorem simple_witness {A : Type} [CommRing A] [IsDomain A] [CharZero A] (x : A)
    {f : ℤ[X]} (monic : f.Monic) (root : aeval x f = 0)
    (crit : aeval x f.derivative = 0) :
    ∃ g : ℤ[X], g.Monic ∧ 0 < g.natDegree ∧ g^2 ∣ f ∧ aeval x g = 0 ∧
      aeval x g.derivative ≠ 0 := by
  have integral : IsIntegral ℤ x := ⟨f,monic,root⟩
  let g := minpoly ℤ x
  have mon : g.Monic := minpoly.monic integral
  have pos : 0<g.natDegree := minpoly.natDegree_pos integral
  have der : aeval x g.derivative ≠ 0 := by
    intro zero
    have dv : g ∣ g.derivative := minpoly.isIntegrallyClosed_dvd integral zero
    have ne : g.derivative ≠ 0 := by rw [Ne,derivative_eq_zero];omega
    have le := natDegree_le_of_dvd dv ne
    rw [natDegree_derivative] at le
    omega
  obtain ⟨u,eq⟩ := (show g ∣ f from minpoly.isIntegrallyClosed_dvd integral root)
  rw [eq,derivative_mul,map_add,map_mul,map_mul,show aeval x g=0 from minpoly.aeval _ _,
      zero_mul,add_zero] at crit
  have zero := (mul_eq_zero.mp crit).resolve_left der
  have dv : g ∣ u := minpoly.isIntegrallyClosed_dvd integral zero
  refine ⟨g,mon,pos,?_,minpoly.aeval _ _,der⟩
  rw [eq,pow_two]
  exact mul_dvd_mul_left _ dv

theorem common_factor {A : Type} [CommRing A] [IsDomain A] [CharZero A] (x : A)
    {k : ℕ} (root : aeval x (cleared k) = 0)
    (crit : aeval x (cleared k).derivative = 0) :
    ∃ g : ℤ[X], g.Monic ∧ 0 < g.natDegree ∧ g^2 ∣ cleared k := by
  obtain ⟨g,m,d,s,_⟩ := simple_witness x (cleared_degree k).1 root crit
  exact ⟨g,m,d,s⟩

theorem repeated {k : ℕ} (h : Exceptional k 0) :
    ∃ g : ℤ[X], g.Monic ∧ 0 < g.natDegree ∧ g^2 ∣ cleared k := by
  obtain ⟨x,e,d⟩ := h
  rw [mul_zero] at e
  have root : aeval x (cleared k) = 0 := by
    rw [aeval_def,←eval_map]
    exact e
  have crit : aeval x (cleared k).derivative = 0 := by
    rw [aeval_def,←eval_map,←derivative_map]
    exact d
  exact common_factor x root crit

theorem no_square {k : ℕ} (hk : 0<k)
    (exclude : ∀ g : ℤ[X], g.Monic → 0 < g.natDegree → ¬ g^2 ∣ cleared k) :
    ∃ J c, Window.Census.Settled k J c := by
  have r : Reports 0 (fun _ => 0) := fun _ => by simp
  have ok : Fixed k (fun _ => 0) := by
    by_contra fail
    obtain ⟨g,h,p,d⟩ := repeated ((exceptional_iff hk r).mpr fail)
    exact exclude g h p d
  obtain ⟨b,pos,small⟩ := (below_iff_fixed hk r.compatible).mpr ok
  exact (settled_iff k hk).mpr ⟨b,pos,by rwa [Window.Census.now_exact]⟩

-- Reduce a large allowance to a shorter remainder polynomial.
def reduce (p : ℕ) (f : ℤ[X]) := f.map (Int.castRingHom (ZMod p))

theorem mod_split (p h : ℕ) (hp : 0<p) :
    reduce p (falling (p+h)) = reduce p (falling p) * reduce p (falling h) ∧
    reduce p (cleared (p+h)) = reduce p (falling p) * reduce p (cleared h) := by
  induction h with
  | zero =>
    simp [reduce,falling,cleared,reduce_p p hp,mod_falling]
  | succ h ih =>
    have f : reduce p (falling (p+(h+1))) = reduce p (falling p) * reduce p (falling (h+1)) := by
      unfold reduce at *
      rw [←Nat.add_assoc,falling,Polynomial.map_mul,ih.1,falling,Polynomial.map_mul,
        Polynomial.map_sub,Polynomial.map_sub,map_C,map_C]
      simp only [Nat.cast_add,map_add,map_natCast,
        ZMod.natCast_self,zero_add]
      ring
    refine ⟨f,?_⟩
    unfold reduce at *
    rw [←Nat.add_assoc] at f ⊢
    rw [cleared,Polynomial.map_add,Polynomial.map_mul,ih.2,f,cleared,
      Polynomial.map_add,Polynomial.map_mul,map_C,map_C]
    simp only [Nat.cast_add,map_add,map_natCast,
        ZMod.natCast_self,zero_add]
    ring

end Window.Settling
