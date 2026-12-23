import Roots14

/- The twelve simple branches leave a monic quadratic. Evaluate it at
   0 and 1 to fix its two low coefficients, then complete the square. -/
noncomputable section
namespace Fourteen
open Polynomial Finset
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 8192

def linearPart (r : H → D) : D[X] := ∏ i, (X-C (r i))

theorem remaining (r : H → D) (inj : Function.Injective r) (roots : ∀ i, f (r i) = 0) :
    ∃ a b : D, p.map (algebraMap ℤ D) = linearPart r * (X^2 + C a * X + C b) := by
  let P := p.map (algebraMap ℤ D)
  have mp : P.Monic := p_monic.map _
  have mg : (linearPart r).Monic := monic_prod_X_sub_C _ _
  have dv : linearPart r ∣ P := by
    have sub : (Multiset.map r (univ : Finset H).val) ≤ P.roots := by
      rw [Multiset.le_iff_subset (Multiset.Nodup.map inj univ.nodup)]
      intro x hx
      obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
      rw [mem_roots mp.ne_zero,Polynomial.IsRoot.def]
      unfold P
      rw [eval_map,← aeval_def,p_at]
      exact roots i
    have hit := (Multiset.prod_X_sub_C_dvd_iff_le_roots mp.ne_zero _).mpr sub
    rw [Multiset.map_map] at hit
    exact hit
  obtain ⟨F,eq⟩ := dv
  have mf := Monic.of_mul_monic_left mg (show (linearPart r * F).Monic by rwa [←eq])
  have dp : P.natDegree = 14 := (p_monic.natDegree_map _).trans p_deg
  have dg : (linearPart r).natDegree = 12 := by
    unfold linearPart
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp [H]
  rw [eq, natDegree_mul mg.ne_zero mf.ne_zero,dg] at dp
  have df : F.natDegree = 2 := by omega
  have fc : F.coeff 2 = 1 := (congrArg F.coeff df).symm.trans mf.coeff_natDegree
  refine ⟨F.coeff 1,F.coeff 0,eq.trans (congrArg (linearPart r * ·) ?_)⟩
  have z := F.as_sum_range_C_mul_X_pow' (n:=3) (by omega)
  simp [Finset.sum_range_succ,fc] at z
  exact z.trans (by ring)

theorem reduce_rz {x y : D} {j k : ℕ} (le : j ≤ k) (h : rz k x = rz k y) : rz j x = rz j y :=
  equal_mod.mpr (dvd_trans (pow_dvd_pow (2:D) le) (equal_mod.mp h))

theorem odd_is_unit (d : ℤ) (h : ¬2 ∣ d) : IsUnit (d:D) := by
  rw [PadicInt.isUnit_iff]
  exact PadicInt.norm_intCast_eq_one_iff.mpr
    (IsCoprime.symm (Int.prime_two.coprime_iff_not_dvd.mpr h))

private theorem strip (d : ℤ) (j : ℕ) (x y : D) (h : ¬2 ∣ d) (le : j+19 ≤ 36)
    (eq : rz 36 (2^j*d*x) = rz 36 (2^j*d*y)) :
    (2:D)^19 ∣ x-y := by
  have e := equal_mod.mp (reduce_rz le eq)
  rw [←mul_sub, pow_add, mul_assoc] at e
  have z : (2:D)^19 ∣ d*(x-y) :=
    (mul_dvd_mul_iff_left (show (2:D)^j ≠ 0 by exact pow_ne_zero _ (by norm_num))).mp e
  exact (odd_is_unit _ h).dvd_mul_left.mp z

theorem prod_dozen {S : Type} [CommMonoid S] (g : H → S) :
    (∏ i, g i) = g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * g 7 * g 8 * g 9 * g 10 * g 11 := by
  unfold H at *
  simp only [Fin.prod_univ_succ,Finset.univ_eq_empty,prod_empty,mul_one,mul_assoc]
  rfl

theorem finish_square (r : H → D)
    (rep : ∀ i, rz 4097 (r i) = (seed i : ZMod (2^4097)))
    (a b : D) (hp : p.map (algebraMap ℤ D) = linearPart r * (X^2 + C a*X + C b)) :
    ∃ s w : D, rz 2 w = 3 ∧ p.map (algebraMap ℤ D) =
      linearPart r * ((X-C s)^2 - C (128^2*w)) := by
  have low (i : H) : rz 36 (r i) = (seed i : ZMod (2^36)) := by
    have eq : rz 4097 (r i) = rz 4097 (seed i:D) := by simpa using rep i
    simpa using reduce_rz (by decide : 36 ≤ 4097) eq
  have prod0 : (∏ i : H, -(seed i : ZMod (2^36))) = 23770847744 := by
    rw [prod_dozen];decide +kernel
  have prod1 : (∏ i : H, (1-(seed i : ZMod (2^36)))) = 18346758144 := by
    rw [prod_dozen];decide +kernel
  have atx (x : D) : f x = (∏ i, (x-r i)) * (x^2 + a*x + b) := by
    rw [←p_at,aeval_def,←eval_map,hp]
    simp [linearPart,eval_prod]
  have z0 := congrArg (rz 36) (atx 0)
  have z1 := congrArg (rz 36) (atx 1)
  simp [low,prod0,prod1] at z0 z1
  have b0 : (2:D)^19 ∣ b-99899492 := by
    apply strip 46427437 9 b 99899492 (by decide) (by decide)
    norm_num only [Int.cast_ofNat]
    rw [map_mul,map_ofNat,← z0]
    unfold f
    simp only [map_add,map_sub,map_pow,map_mul,map_ofNat,map_zero]
    decide +kernel
  have b1 : (2:D)^19 ∣ (1+a+b)-7978065 := by
    apply strip 4479189 12 (1+a+b) 7978065 (by decide) (by decide)
    norm_num only [Int.cast_ofNat]
    rw [map_mul,map_ofNat,map_add,map_add,map_one,← z1]
    unfold f
    simp only [map_add,map_sub,map_pow,map_mul,map_ofNat,map_one]
    decide +kernel
  obtain ⟨v,hv⟩ := b0
  obtain ⟨u,hu⟩ := b1
  let t := v-u
  let s := 45960714+2^18*t
  let w := 128929878631+32*(45960714*t+2^17*t^2-v)
  have es : a = -2*s := by unfold s t;linear_combination hu - hv
  have ew : b = s^2-128^2*w := by unfold s w;linear_combination hv
  refine ⟨s,w,?_,?_⟩
  · unfold w
    rw [map_add,map_mul,map_ofNat,map_ofNat]
    rw [show (32:ZMod (2^2))=0 by decide,zero_mul,add_zero]
    decide
  · rw [hp,es,ew]
    simp only [map_neg,map_mul,map_sub,map_pow,map_ofNat]
    ring

end Fourteen
