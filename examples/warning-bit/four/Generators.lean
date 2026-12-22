import Roots4
noncomputable section
namespace Four
open Polynomial Finset

def q {R : Type} [CommRing R] (x y : R) : R :=
  x^3+x^2*y+x*y^2+y^3-2*(x^2+x*y+y^2)+11*(x+y)+14

theorem diff {R : Type} [CommRing R] (x y : R) :
    (x-y)*q x y = f x - f y := by unfold q f; ring

theorem matches_seed (n : ℤ) (big : 2^29 ∣ f n) (i : I) (hi : n%4=i.val) :
    n ≡ seed i [ZMOD (2:ℤ)^28] := by
  have sd := good_seeds i
  have a : (n:ZMod 4) = (seed i:ZMod 4) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr (show n % 4 = seed i % 4 by omega)
  have eq : q n (seed i) ≡ der (seed i) [ZMOD 4] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ 4).mp
    unfold q der
    push_cast
    rw [a]
    ring
  have e : q n (seed i)%4=2 := eq.eq.trans sd.2.2
  let u := q n (seed i)/2
  have ue : q n (seed i)=u*2 := by unfold u;omega
  have cp : IsCoprime (2:ℤ) u := Int.prime_two.coprime_iff_not_dvd.mpr (by unfold u;omega)
  have h : (2:ℤ)^29 ∣ (n-seed i)*q n (seed i) := by
    rw [diff]
    exact dvd_sub big (dvd_trans (pow_dvd_pow (2:ℤ) (by decide : 29≤30)) sd.2.1)
  rw [ue,←mul_assoc,show (2:ℤ)^29=2^28*2 by norm_num] at h
  apply Int.ModEq.symm
  apply Int.modEq_iff_dvd.mpr
  apply cp.pow_left.dvd_of_dvd_mul_right
  exact (mul_dvd_mul_iff_right (by norm_num : (2:ℤ) ≠ 0)).mp h

def gen (u a : ℤ) : Poly := C (f a / 3) + C ((u-a)/3) * q (C a) X

@[simp] theorem at_gen (u a : ℤ) (z : D) :
    aeval z (gen u a) = ((f a / 3:ℤ):D)+(((u-a)/3:ℤ):D)*q (a:D) z := by
  simp [gen,q,map_ofNat]

theorem gen_eq (a u : ℤ) (d : ℕ) (e : f a = 3*2^d) (m : (u-a)%3=0)
    (z : D) (hz : f z = 0) : aeval z (gen u a) * ((a:D)-z) = 2^d * ((u:D)-z) := by
  have eq : f a / 3 = 2^d := by rw [e,Int.mul_ediv_cancel_left _ (by decide)]
  have d1 := diff (a:D) z
  rw [hz,sub_zero] at d1
  have d2 : f (a:D) = 3 * 2^d := by unfold f at *;exact_mod_cast e
  rw [d2] at d1
  have two : (u:D)-a = 3 * (((u-a)/3 : ℤ):D) := by
    exact_mod_cast (by omega : u-a=3*((u-a)/3))
  rw [at_gen,eq]
  push_cast
  linear_combination ((((u-a)/3 : ℤ):D)) * d1 - (2^d) * two

theorem gen_pure (r : I → D) (hr : Split r) (a u : ℤ) (d c : ℕ)
    (e : f a = 3*2^d) (m : (u-a)%3=0) (eu : f u = 3*2^c) : Pure (gen u a) := by
  have h := prod_congr (s₁:=univ) (s₂:=univ) rfl (fun i _ => gen_eq a u d e m _ (root_at _ hr i))
  rw [prod_mul_distrib,← prod_at _ hr,← product_eq _ hr,
    prod_mul_distrib,← product_eq _ hr,prod_const] at h
  have ea : f (a:D) = ((3:ℤ)*2^d:ℤ) := by unfold f at *;exact_mod_cast e
  have eb : f (u:D) = ((3:ℤ)*2^c:ℤ) := by unfold f at *;exact_mod_cast eu
  rw [ea,eb,card_univ,Fintype.card_fin] at h
  refine ⟨d*3+c, ?_⟩
  apply Int.cast_injective (α:=D)
  apply mul_right_cancel₀ (show (((3:ℤ)*2^d:ℤ):D) ≠ 0 by push_cast;norm_num)
  rw [h]
  push_cast
  rw [pow_add,pow_mul]
  ring

def polys (n : ℤ) (j : L) : J → Poly :=
  ![gen (-1) 2,gen 3 0,gen 4 1,gen 9 0,gen n (j.val:ℤ),C 2]

theorem all_pure (r : I → D) (hr : Split r) (n : ℤ) (j : L) (hj : n%3=j.val)
    (e : ℕ) (h : f n=3*2^e) (i : J) : Pure (polys n j i) := by
  fin_cases i
  · exact gen_pure r hr 2 (-1) 5 3 (by decide) (by decide) (by decide)
  · exact gen_pure r hr 0 3 3 6 (by decide) (by decide) (by decide)
  · exact gen_pure r hr 1 4 4 7 (by decide) (by decide) (by decide)
  · exact gen_pure r hr 0 9 3 11 (by decide) (by decide) (by decide)
  · have a : ∀ t : L, f (t.val:ℤ) = 3*2^(3+t.val) := by decide
    exact gen_pure r hr j.val n (3+j.val) e (a j) (by omega) h
  · change Pure (C 2)
    refine ⟨4,?_⟩
    apply Int.cast_injective (α:=D)
    rw [prod_at _ hr,Fin.prod_univ_four]
    norm_num [map_ofNat]

end Four
