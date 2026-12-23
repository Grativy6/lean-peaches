import Paired14

/- Normalizing the two coordinates together loses at most one bit. -/
noncomputable section
namespace Fourteen
open QuadraticAlgebra
set_option maxHeartbeats 1000000
variable {w : D}

theorem pair_even (hw : rz 2 w = 3) (x : Pair w)
    (h : (2:D)^2 ∣ x.norm) : ∃ y : Pair w, x = (2:D) • y := by
  have test : ∀ a b : ZMod (2^2), a*a - 3*b*b = 0 →
      (a=0 ∨ a=2) ∧ (b=0 ∨ b=2) := by decide
  have e := rz_dvd.mpr h
  rw [norm_def,zero_mul,zero_mul,add_zero,map_sub,map_mul,map_mul,map_mul,hw] at e
  have div (a : D) (ha : rz 2 a = 0 ∨ rz 2 a = 2) : (2:D) ∣ a := by
    have d : (2:D) ∣ (2:D)^2 := by rw [sq]; exact dvd_mul_right _ _
    rcases ha with hz|ht
    · exact d.trans (rz_dvd.mp hz)
    · have u : rz 2 a = rz 2 (2:D) := by rw [map_ofNat];exact ht
      have p := dvd_add (d.trans (equal_mod.mp u)) (dvd_refl (2:D))
      rwa [sub_add_cancel] at p
  obtain ⟨aa,bb⟩ := test _ _ e
  obtain ⟨u,hu⟩ := div x.re aa
  obtain ⟨v,hv⟩ := div x.im bb
  refine ⟨⟨u,v⟩,?_⟩
  exact QuadraticAlgebra.ext hu hv

theorem pair_div (hw : rz 2 w = 3) (x : Pair w) (k : ℕ)
    (h : (2:D)^(2*k) ∣ x.norm) : ∃ y : Pair w, x = ((2:D)^k) • y := by
  induction k generalizing x with
  | zero => exact ⟨x,by simp⟩
  | succ k ih =>
    rw [Nat.mul_succ,add_comm,pow_add] at h
    obtain ⟨a,ha⟩ := pair_even hw x ((dvd_mul_right _ _).trans h)
    rw [ha,QuadraticAlgebra.norm_smul,smul_eq_mul] at h
    have hd := (mul_dvd_mul_iff_left (show (2:D)^2 ≠ 0 by norm_num)).mp h
    obtain ⟨v,hv⟩ := ih a hd
    exact ⟨v,by rw [ha,hv,smul_smul,pow_succ']⟩

def corePair (x : Pair w) : Pair w :=
  open Classical in
  if h : ∃ y : Pair w, x = ((2:D)^(x.norm.valuation/2)) • y then Classical.choose h else 0

theorem pair_split (hw : rz 2 w = 3) (x : Pair w) (hne : x.norm ≠ 0) :
    x = ((2:D)^(x.norm.valuation/2)) • corePair x := by
  have d : (2:D)^x.norm.valuation ∣ x.norm := by
    have e : x.norm = (PadicInt.unitCoeff hne : D)*2^x.norm.valuation := by
      simpa using PadicInt.unitCoeff_spec hne
    exact ⟨_,e.trans (mul_comm _ _)⟩
  have h := pair_div hw x (x.norm.valuation/2)
    ((pow_dvd_pow _ (show 2*(x.norm.valuation/2) ≤ x.norm.valuation by omega)).trans d)
  unfold corePair
  rw [dite_eq_left h]
  exact Classical.choose_spec h

abbrev Tag := ZMod (2^96)
def pair_tag (x : Pair w) : Tag × Tag :=
  (rz 96 (corePair x).re,rz 96 (corePair x).im)

theorem pair_tag_eq (x y : Pair w) (h : pair_tag x = pair_tag y) (m : ℕ) :
    rz 96 (corePair x + (m:D) • corePair y).norm =
      rz 96 (((1+(m:D)) • corePair y).norm) := by
  have a := congrArg Prod.fst h
  have b := congrArg Prod.snd h
  change rz 96 (corePair x).re = rz 96 (corePair y).re at a
  change rz 96 (corePair x).im = rz 96 (corePair y).im at b
  simp only [norm_def,re_add,im_add,re_smul,im_smul,smul_eq_mul,map_add,map_mul,map_sub,
    map_one,a,b]
  ring

end Fourteen
