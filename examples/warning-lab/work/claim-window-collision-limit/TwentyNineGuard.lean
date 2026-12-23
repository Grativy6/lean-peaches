import PairIdentity

namespace Window.FixedPair
open Window.PrimeBand Window.Turn
variable {p a a' v v' x y : ℤ}

theorem respects (t : Terms) (l : x ≡ a [ZMOD p]) (r : y ≡ v [ZMOD p]) :
    atPair x y t ≡ atPair a v t [ZMOD p] := by
  induction t with
  | nil => exact Int.ModEq.refl _
  | cons z t ih =>
    obtain ⟨i,j,c⟩ := z
    exact (((l.pow i).mul_left c).mul (r.pow j)).add ih

theorem data_respects (l : a ≡ a' [ZMOD p]) (r : v ≡ v' [ZMOD p]) :
    bottom a v ≡ bottom a' v' [ZMOD p] ∧ top a v ≡ top a' v' [ZMOD p] := by
  have t : deviation a v ≡ deviation a' v' [ZMOD p] :=
    (r.pow 2).sub (l.mul_left _)
  exact ⟨respects _ r t,respects _ r t⟩

theorem reading_equation {n : ℕ}
    (first : atRow count16 n ≡ a [ZMOD p]) (second : atRow fit16 n ≡ v [ZMOD p]) :
    shift 16 n*bottom a v ≡ top a v [ZMOD p] := by
  obtain ⟨t,u⟩ := data_respects first second
  have h := t.symm.mul_left (shift 16 n)
  rw [row_identity] at h
  exact h.trans u

def blocked (p x y : ℕ) := decide ((p:ℤ)∣atPair x y den ∧ (p:ℤ)∣atPair x y num)

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem clear_grid :
    (List.range 29).all (fun u => (List.range 29).all (fun w => !(blocked 29 u w)))=true := by
  decide +kernel

theorem clear_pair (x y : ℤ) :
    ¬ ((29:ℤ)∣atPair x y den ∧ (29:ℤ)∣atPair x y num) := by
  let a := (x%29).toNat
  let b := (y%29).toNat
  have ax : 0≤x%29 := Int.emod_nonneg _ (by decide)
  have byy : 0≤y%29 := Int.emod_nonneg _ (by decide)
  have aa := Int.emod_lt_of_pos x (by decide : (0:ℤ)<29)
  have bb := Int.emod_lt_of_pos y (by decide : (0:ℤ)<29)
  have l : x ≡ (a:ℤ) [ZMOD 29] := by
    unfold a
    rw [Int.toNat_of_nonneg ax]
    exact (Int.emod_emod _ _).symm
  have r : y ≡ (b:ℤ) [ZMOD 29] := by
    unfold b
    rw [Int.toNat_of_nonneg byy]
    exact (Int.emod_emod _ _).symm
  have row := List.all_eq_true.mp clear_grid a (List.mem_range.mpr (by unfold a;omega))
  have safe := List.all_eq_true.mp row b (List.mem_range.mpr (by unfold b;omega))
  rintro ⟨d,n⟩
  have t : blocked 29 a b=true := decide_eq_true
    ⟨(respects den l r).dvd_iff.mp d,(respects num l r).dvd_iff.mp n⟩
  rw [t] at safe
  contradiction

theorem not_both (a v : ℤ) : ¬ ((29:ℤ)∣bottom a v ∧ (29:ℤ)∣top a v) :=
  clear_pair v (deviation a v)

theorem nonzero (a v : ℤ) : bottom a v≠0 ∨ top a v≠0 := by
  by_contra! h
  apply not_both a v
  rw [h.1,h.2]
  exact ⟨dvd_zero _,dvd_zero _⟩

theorem denominator (n : ℕ) :
    ¬ (29:ℤ) ∣ bottom (atRow count16 n) (atRow fit16 n) := by
  intro h
  exact not_both _ _ ⟨h,by rw [←row_identity];exact dvd_mul_of_dvd_right h _⟩

end Window.FixedPair
