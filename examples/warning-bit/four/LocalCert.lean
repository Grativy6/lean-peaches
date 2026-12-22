import Generators
noncomputable section
namespace Four
open Polynomial Finset

def elsewhere (i : I) (k : L) : I :=
  if k.val < i.val then ⟨k.val, by omega⟩ else ⟨k.val+1,by omega⟩

def representative (i : I) (j : L) : ℤ :=
  seed i + 2^28 * (((j.val:ℤ) - seed i)%3)

def sample (s a b : ℤ) := f b / 3 + (a-b)/3 * q b s

def coeff (i : I) (j : L) (k : L) : J → ℤ :=
  let s := seed (elsewhere i k)
  ![sample s (-1) 2,sample s 3 0,sample s 4 1,sample s 9 0,
    sample s (representative i j) (j.val:ℤ),2]

theorem eval_residue (x : D) (s : ℤ) (h : rz 28 x = (s : ZMod (2^28))) (a b : ℤ) :
    rz 28 (aeval x (gen a b)) = (sample s a b : ZMod (2^28)) := by
  rw [at_gen]
  simp only [map_add,map_mul,map_intCast,sample,q,map_sub,map_pow,map_ofNat,h]
  push_cast
  rfl

theorem congr_eval (r : I → D) (rpin : ∀ i, rz 28 (r i) = (seed i : ZMod (2^28)))
    (n : ℤ) (i : I) (j : L) (hi : n ≡ seed i [ZMOD (2:ℤ)^28]) (hj : n%3=j.val)
    (k : L) (z : J) :
    rz 28 (aeval (r (elsewhere i k)) (polys n j z)) = (coeff i j k z : ZMod (2^28)) := by
  have ev := eval_residue _ _ (rpin (elsewhere i k))
  fin_cases z
  · exact ev (-1) 2
  · exact ev 3 0
  · exact ev 4 1
  · exact ev 9 0
  · let a : ℤ := j.val
    have nr : (((n-a)/3:ℤ):ZMod (2^28)) = (((representative i j-a)/3:ℤ):ZMod (2^28)) := by
      rw [ZMod.intCast_eq_intCast_iff]
      have h : n % 268435456 = seed i % 268435456 := hi
      change (n-a)/3%268435456 = (representative i j-a)/3%268435456
      unfold a representative
      norm_num
      omega
    change rz 28 (aeval (r (elsewhere i k)) (gen n a)) =
      (sample _ (representative i j) a : ZMod (2^28))
    rw [ev]
    unfold sample
    push_cast
    rw [nr]
  · change rz 28 (aeval _ (C 2)) = ((2:ℤ):ZMod (2^28))
    simp [map_ofNat]

def Good (a : ℤ) (v e c : ℕ) : Prop :=
  v ≤ 14 ∧ a % ((2:ℤ)^(v+14)) = (c:ℤ)*2^v ∧
  c%2=1 ∧ c^2%16384 = 25^e%16384

instance decGood (a : ℤ) (v e c : ℕ) : Decidable (Good a v e c) := by unfold Good;infer_instance

theorem local_cert (x : D) (a : ℤ) (v e c : ℕ)
    (p : rz 28 x = (a:ZMod (2^28))) (h : Good a v e c) :
    ∃ u : Dˣ, x = (u:D)*2^v ∧ rz 14 ((u:D)^2) = 25^e := by
  obtain ⟨bound,low,odd,sig⟩ := h
  have high : (2:D)^(v+14) ∣ x - (a:D) := by
    have eq : rz 28 x = rz 28 (a:D) := by simpa using p
    exact dvd_trans (pow_dvd_pow _ (by omega : v+14≤28)) (equal_mod.mp eq)
  have low' : (2:ℤ)^(v+14) ∣ a - (c:ℤ)*2^v := by
    have r := Int.emod_add_mul_ediv a ((2:ℤ)^(v+14))
    rw [low] at r
    exact ⟨a / ((2:ℤ)^(v+14)),by linarith only [r]⟩
  have cast : (2:D)^(v+14) ∣ (a:D)-(c:D)*2^v := by
    have d := Int.cast_dvd_cast (α:=D) _ _ low'
    push_cast at d
    exact d
  obtain ⟨t,ht⟩ : (2:D)^(v+14) ∣ x-(c:D)*2^v := by
    have both := dvd_add high cast
    rwa [sub_add_sub_cancel] at both
  let w : D := c + 2^14*t
  have wlow : ∀ m : ℕ, m ≤ 14 → rz m w = (c : ZMod (2^m)) := by
    intro m le
    have e : rz m w = rz m (c:D) := by
      rw [equal_mod]
      unfold w
      rw [add_sub_cancel_left]
      exact dvd_trans (pow_dvd_pow _ le) (dvd_mul_right _ _)
    simpa using e
  have unit : IsUnit w := by
    rw [PadicInt.isUnit_iff]
    refine le_antisymm (PadicInt.norm_le_one _) (le_of_not_gt ?_)
    intro lt
    have d := (PadicInt.norm_lt_one_iff_dvd w).mp lt
    have ze : rz 1 w = 0 := rz_dvd.mpr (by simpa using d)
    rw [wlow _ (by decide)] at ze
    have z : (c:ZMod 2)=((0:ℕ):ZMod 2) := by simpa using ze
    rw [ZMod.natCast_eq_natCast_iff] at z
    change c % 2 = 0 % 2 at z
    omega
  refine ⟨unit.unit, ?_, ?_⟩
  · change x=w*2^v
    rw [sub_eq_iff_eq_add.mp ht,pow_add]
    unfold w
    ring
  · change rz 14 (w^2) = 25^e
    rw [map_pow,wlow _ (by decide)]
    have eq : ((c^2:ℕ):U) = ((25^e:ℕ):U) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr sig
    push_cast at eq
    exact eq

end Four
