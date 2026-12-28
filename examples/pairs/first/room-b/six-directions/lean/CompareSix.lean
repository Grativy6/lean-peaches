import SixDirections

noncomputable section
namespace CompareSix
open SixDirections Polynomial Window.Roots Window.Settling Stripes.Phase
open scoped Classical

def atC (P : ℤ[X]) := P.map (Int.castRingHom ℂ)
def atTwo (P : ℤ[X]) := P.map (Int.castRingHom ℤ_[2])
def first (P : ℤ[X]) := P.map (Int.castRingHom (ZMod 2))
def binaryCount (P : ℤ[X]) := (atTwo P).roots.toFinset.card
def sixNonreal (P : ℤ[X]) := P.Monic ∧ P.natDegree=6 ∧
    (atC P).roots.toFinset.card=6 ∧ (atC P).Separable ∧
    ∀ z ∈ (atC P).roots, z.im ≠ 0

theorem analytic (k : Nat) : Six.turns k ∧ Six.counted k ∧ Six.onAxis k :=
  ⟨Six.supplied k,original_law k,axis_law k⟩

theorem workshop : sixNonreal (cleared 6) ∧ binaryCount (cleared 6)=6 := by
  exact ⟨⟨(cleared_degree _).1,(cleared_degree _).2,original_law 6,
    separated 6,Six.true_even 3⟩,census_law⟩

theorem change_ring {R : Type} [CommRing R] :
    (Six.test ℤ).map (Int.castRingHom R)=Six.test R := by
  simp [Six.test,Six.g,Polynomial.map_ofNat]

theorem control : sixNonreal (Six.test ℤ) ∧ binaryCount (Six.test ℤ)=1 := by
  unfold sixNonreal binaryCount atC atTwo
  rw [change_ring,change_ring]
  refine ⟨⟨?_,Six.degree,Six.six,Six.simple,Six.nonreal⟩,missing_law.1⟩
  unfold Monic leadingCoeff
  rw [Six.degree]
  unfold Six.test Six.g
  compute_degree!

theorem contrast :
    ∃ P Q : ℤ[X], sixNonreal P ∧ sixNonreal Q ∧ first P=first Q ∧
       binaryCount P=6 ∧ binaryCount Q=1 := by
  refine ⟨cleared 6,Six.test ℤ,workshop.1,control.1,?_,workshop.2,control.2⟩
  unfold first
  rw [change_ring,Six.same_mod_two]

theorem finite_pair (n : Nat) :
    ∃ u : ℤ, 0≤u ∧ u<2^n ∧ ∀ x : ℤ, 0≤x → x<2^(n+1) →
      (2^(n+1)∣Six.g x ↔ x=u ∨ x=u+2^n) := by
  obtain ⟨u,p,q,e⟩ := width_law n
  refine ⟨u,p,q,fun x lo hi => ?_⟩
  change ∀ x : ℤ, 2^(n+1)∣Six.g x ↔ 2^n∣x-u at e
  rw [e]
  constructor
  · rintro ⟨k,eq⟩
    rw [pow_succ] at hi
    have z : k=0 ∨ k=1 := by
      by_contra! h
      rcases lt_or_ge k 0 with l|l
      · nlinarith [mul_le_mul_of_nonneg_left (show k≤-1 by omega) (by omega : 0≤(2:ℤ)^n)]
      · nlinarith [mul_le_mul_of_nonneg_left (show 2≤k by omega) (by omega : 0≤(2:ℤ)^n)]
    rcases z with rfl|rfl <;> simp at eq <;> omega
  · rintro (rfl|rfl) <;> simp

end CompareSix
