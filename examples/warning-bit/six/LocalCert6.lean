import Generators6
noncomputable section
namespace Six
open Polynomial Finset

def elsewhere (i : I) (k : L) : I :=
  if k.val < i.val then ⟨k.val, by omega⟩ else ⟨k.val+1,by omega⟩

abbrev M := ZMod (2^72)
def rep (i : I) (t : T) : ℤ := (seed i - t.val) * 4407542050678335532783

def coeff (i : I) (t : T) (k : L) (j : J) : ℤ :=
  (inputs t (rep i t) j).ev (seed (elsewhere i k))

theorem congr_u (t : T) (u : ℤ) (i : I)
    (h : (t.val:ℤ) + 15*u ≡ seed i [ZMOD (2:ℤ)^72]) :
    (u:M) = (rep i t:M) := by
  have q : (↑((t.val:ℤ) + 15*u):M) = (seed i:M) :=
    (ZMod.intCast_eq_intCast_iff _ _ (2^72)).mpr h
  push_cast at q
  unfold rep
  push_cast
  rw [←q,add_sub_cancel_left,mul_comm (15:M),mul_assoc]
  have inv : (15:M)*4407542050678335532783 = 1 := by decide +kernel
  rw [inv,mul_one]

theorem congr_delta (x y : ℤ) (e : (x:M) = (y:M)) : (delta x:M) = (delta y:M) := by
  have a := congrArg (fun b : ℤ => (b:M)) (delta_eq x)
  have b := congrArg (fun b : ℤ => (b:M)) (delta_eq y)
  push_cast at a b
  rw [e] at a
  have inv : (3148244321913096809131:M) * 3 = 1 := by decide +kernel
  have eq := congrArg (fun v => (3148244321913096809131:M)*v) (a.trans b.symm)
  simpa only [←mul_assoc,inv,one_mul] using eq

theorem ev_residue (w : E) (x : D) (s : ℤ) (h : rz 72 x = (s:M)) :
    rz 72 (aeval x w.poly) = ((w.ev s:ℤ):M) := by
  rw [E.at_poly]
  simp only [E.ev,map_add,map_mul,map_pow,map_intCast,h]
  push_cast
  rfl

theorem form_congr (w : Patch) (u v s : ℤ) (e : (u:M) = (v:M)) :
    (((w.form u).ev s : ℤ) : M) = (((w.form v).ev s : ℤ) : M) := by
  simp only [Patch.form,E.ev_plus,E.ev_scale]
  push_cast
  rw [e,congr_delta _ _ e]

theorem congr_eval (r : I → D) (rpin : ∀ i, rz 72 (r i) = (seed i : M))
    (u : ℤ) (i : I) (t : T) (hi : (t.val:ℤ)+15*u ≡ seed i [ZMOD (2:ℤ)^72])
    (k : L) (z : J) :
    rz 72 (aeval (r (elsewhere i k)) (polys t u z)) = (coeff i t k z : M) := by
  unfold polys coeff
  rw [ev_residue _ _ _ (rpin (elsewhere i k))]
  unfold inputs
  split
  · rfl
  · exact form_congr (patch t) _ _ _ (congr_u t u i hi)

def Good (a : ℤ) (v e c : ℕ) : Prop :=
  v ≤ 58 ∧ a % ((2:ℤ)^(v+14)) = (c:ℤ)*2^v ∧
  c%2=1 ∧ c^2%16384 = 25^e%16384

instance decGood (a : ℤ) (v e c : ℕ) : Decidable (Good a v e c) := by unfold Good;infer_instance

theorem local_cert (x : D) (a : ℤ) (v e c : ℕ)
    (p : rz 72 x = (a:ZMod (2^72))) (h : Good a v e c) :
    ∃ u : Dˣ, x = (u:D)*2^v ∧ rz 14 ((u:D)^2) = 25^e := by
  obtain ⟨bound,low,odd,sig⟩ := h
  have high : (2:D)^(v+14) ∣ x - (a:D) := by
    have eq : rz 72 x = rz 72 (a:D) := by simpa using p
    exact dvd_trans (pow_dvd_pow _ (by omega : v+14≤72)) (equal_mod.mp eq)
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

end Six
