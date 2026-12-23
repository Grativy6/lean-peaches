import Combine12
noncomputable section
namespace Twelve
set_option exponentiation.threshold 8192
open Polynomial Finset


def elsewhere (i : I) (k : L) : I :=
  if k.val < i.val then ⟨k.val, by omega⟩ else ⟨k.val+1,by omega⟩

abbrev M := ZMod (2^416)
def rescale : ℤ := 92763290909351625618852471076835663544513320845002543837988050205024765253190238039350995574592343378909392004459574071969079
def sample (g : Poly) (s : ℤ) : ℤ := ((num g).ev s : ℤ)*rescale

theorem ev_residue (w : Poly) (x : D) (s : ℤ) (h : rz 416 x = (s:M)) :
    rz 416 (see x w) = (sample w s:M) := by
  have eq : rz 416 ((num w).ev x) = (((num w).ev s:ℤ):M) := by
    simp only [E.ev,map_add,map_mul,map_pow,map_intCast,h]
    push_cast
    rfl
  rw [←unscale,map_mul,map_ofNat] at eq
  unfold sample
  rw [Int.cast_mul,←eq,mul_comm (135:M),mul_assoc,
    show (135:M)*(rescale:M)=1 by decide +kernel, mul_one]

structure Reading where
  v : ℕ
  e : ℕ
  c : ℕ

def Sees (x : D) (v e : ℕ) : Prop :=
  ∃ u : Dˣ, x = (u:D)*2^v ∧ rz 23 ((u:D)^2) = 25^e

theorem sees_mul {x y : D} {v e v' e' : ℕ} (a : Sees x v e) (b : Sees y v' e') :
    Sees (x*y) (v+v') (e+e') := by
  obtain ⟨u,hu,qu⟩ := a
  obtain ⟨w,hw,qw⟩ := b
  refine ⟨u*w,?_,?_⟩
  · rw [hu,hw,pow_add,Units.val_mul];ring
  · rw [Units.val_mul,mul_pow,map_mul,qu,qw,pow_add]

def Good (a : ℤ) (r : Reading) : Prop :=
  r.v ≤ 393 ∧ a % ((2:ℤ)^(r.v+23)) = (r.c:ℤ)*2^r.v ∧
  r.c%2=1 ∧ (r.c:U)^2 = 25^r.e

instance (a : ℤ) (r : Reading) : Decidable (Good a r) := by unfold Good;infer_instance

theorem local_cert (x : D) (a : ℤ) (r : Reading)
    (p : rz 416 x = (a:M)) (h : Good a r) : Sees x r.v r.e := by
  rcases r with ⟨v,e,c⟩
  change Sees x v e
  change v ≤ 393 ∧ a % ((2:ℤ)^(v+23)) = (c:ℤ)*2^v ∧ c%2=1 ∧ (c:U)^2 = 25^e at h
  obtain ⟨bound,low,odd,sig⟩ := h
  have high : (2:D)^(v+23) ∣ x - (a:D) := by
    have eq : rz 416 x = rz 416 (a:D) := by simpa using p
    exact dvd_trans (pow_dvd_pow _ (by omega : v+23≤416)) (equal_mod.mp eq)
  have low' : (2:ℤ)^(v+23) ∣ a - (c:ℤ)*2^v := by
    have r := Int.emod_add_mul_ediv a ((2:ℤ)^(v+23))
    rw [low] at r
    exact ⟨a / ((2:ℤ)^(v+23)),by linarith only [r]⟩
  have cast : (2:D)^(v+23) ∣ (a:D)-(c:D)*2^v := by
    have d := Int.cast_dvd_cast (α:=D) _ _ low'
    push_cast at d
    exact d
  obtain ⟨t,ht⟩ : (2:D)^(v+23) ∣ x-(c:D)*2^v := by
    have both := dvd_add high cast
    rwa [sub_add_sub_cancel] at both
  let w : D := c + 2^23*t
  have wlow : ∀ m : ℕ, m ≤ 23 → rz m w = (c : ZMod (2^m)) := by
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
  · change rz 23 (w^2) = 25^e
    rw [map_pow,wlow _ (by decide)]
    exact sig

def magic : ℤ := 106546640312087039933632161009195407491248678322767654082063970507513898014710049587501354688497392676491658398039798371208383

def delta (i : I) (k : L) : ℤ := (seed i - seed (elsewhere i k))*magic

theorem divide_467775 (n : ℤ) (i : I) (k : L) (z : D)
    (hi : n ≡ seed i [ZMOD (2:ℤ)^416]) (hz : rz 416 z = (seed (elsewhere i k):M)) :
    ∃ y : D, 467775*y = n-z ∧ rz 416 y = (delta i k:M) := by
  have up : IsUnit (467775:D) := by
    rw [PadicInt.isUnit_iff]
    have h : ‖((467775:ℤ):D)‖ = 1 := by
      apply PadicInt.norm_intCast_eq_one_iff.mpr
      apply IsCoprime.symm
      apply Int.prime_two.coprime_iff_not_dvd.mpr
      decide
    exact_mod_cast h
  obtain ⟨y,eq⟩ := (show (467775:D) ∣ (n:D)-z from up.dvd)
  refine ⟨y,eq.symm,?_⟩
  have en : (n:M) = (seed i:M) := (ZMod.intCast_eq_intCast_iff _ _ (2^416)).mpr hi
  have ex := congrArg (rz 416) eq
  rw [map_sub,map_intCast,en,hz,map_mul,map_ofNat] at ex
  unfold delta
  push_cast
  have ok : (467775:M)*(magic:M) = 1 := by decide +kernel
  rw [ex,mul_comm (467775:M),mul_assoc,ok,mul_one]

end Twelve
