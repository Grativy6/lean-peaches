import Roots6

namespace Six

def q {R : Type} [CommRing R] (x y : R) : R :=
  x^5+x^4*y+x^3*y^2+x^2*y^3+x*y^4+y^5 -
  9*(x^4+x^3*y+x^2*y^2+x*y^3+y^4) + 55*(x^3+x^2*y+x*y^2+y^3) -
  75*(x^2+x*y+y^2) + 304*(x+y) + 444

theorem diff {R : Type} [CommRing R] (x y : R) :
    (x-y)*q x y = f x - f y := by unfold q f; ring

private theorem mod32 (n : ℤ) (h : 512 ∣ f n) : ∃ i, n % 32 = seed i % 32 := by
  have tab : ∀ t : Fin 512, 512 ∣ f (t.val:ℤ) → ∃ i, (t.val:ℤ)%32 = seed i%32 := by
    decide +kernel
  let t : Fin 512 := ⟨(n%512).toNat,by omega⟩
  have he : (t.val:ℤ) = n%512 := by unfold t; simp;omega
  have en : (n:ZMod 512) = ((t.val:ℤ):ZMod 512) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr (show n%512 = (t.val:ℤ)%512 by omega)
  have eq : f n ≡ f (t.val:ℤ) [ZMOD 512] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ 512).mp
    unfold f
    push_cast at en ⊢
    rw [en]
  have hh := eq.eq
  obtain ⟨i,u⟩ := tab t (by omega)
  exact ⟨i,by omega⟩

-- The quotient in the difference of two values can consume at most
-- four powers of two once the two arguments match modulo 32.
theorem matches_seed (n : ℤ) (k : ℕ) (lo : 5 ≤ k) (hi : k ≤ 72)
    (big : 2^(k+4) ∣ f n) : ∃ i, n ≡ seed i [ZMOD (2:ℤ)^k] := by
  obtain ⟨i,hi32⟩ := mod32 n (dvd_trans (show (512:ℤ) ∣ (2:ℤ)^(k+4) from
    pow_dvd_pow (2:ℤ) (show 9≤k+4 by omega)) big)
  refine ⟨i,?_⟩
  obtain ⟨sd,hk,hder⟩ := good_seeds i
  have a : (n:ZMod 32) = (seed i:ZMod 32) := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hi32
  have eq : q n (seed i) ≡ der (seed i) [ZMOD 32] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ 32).mp
    unfold q der
    push_cast
    rw [a]
    ring
  have e := eq.eq
  let u := q n (seed i)/divi i
  have ue : q n (seed i)=u*divi i ∧ ¬2 ∣ u ∧ divi i ∣ (2:ℤ)^4 ∧ divi i ≠ 0 := by
    unfold u
    rcases hk with r|r|r <;> rw [r] at hder ⊢ <;> norm_num at hder ⊢ <;> omega
  have cp := Int.prime_two.coprime_iff_not_dvd.mpr ue.2.1
  have h : (2:ℤ)^(k+4) ∣ (n-seed i)*q n (seed i) := by
    rw [diff]
    exact dvd_sub big (dvd_trans (pow_dvd_pow (2:ℤ) (by omega : k+4≤77)) sd)
  rw [ue.1,←mul_assoc,pow_add] at h
  apply Int.ModEq.symm
  apply Int.modEq_iff_dvd.mpr
  apply cp.pow_left.dvd_of_dvd_mul_right
  exact (mul_dvd_mul_iff_right ue.2.2.2).mp (dvd_trans (mul_dvd_mul_left _ ue.2.2.1) h)

end Six
