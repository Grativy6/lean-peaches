import SecantLimit

noncomputable section
namespace Stripes.Slide
open Polynomial Finset Center Density Phase Window.Settling Window.Block

variable {a b k m u h j x y : ℕ} {s : Finset ℕ}

def old (b p a : ℕ) := (2:ℤ)^p ∣ (cleared b).eval (a:ℤ)

theorem derivative_cap (pos : 0 < b) (price : old b (horizon b) a) :
    ∃ v < horizon b, OrderTwo v ((cleared b).derivative.eval (a:ℤ)) := by
  have bad : ¬(2:ℤ)^horizon b ∣ (cleared b).derivative.eval (a:ℤ) := by
    intro d
    have near : Window.Settling.Near b 0 (horizon b) a := ⟨by simpa [old] using price,d⟩
    have z := near_divides pos near
    rw [cast_twos] at z
    exact (true_depth (Int.natAbs_pos.mpr (nonzero_test _))).2 z
  obtain ⟨v,ord⟩ := OrderTwo.exists_of_ne
    (show (cleared b).derivative.eval (a:ℤ) ≠ 0 by intro eq;simp [eq] at bad)
  exact ⟨v,by by_contra! high;exact bad (dvd_trans (pow_dvd_pow _ high) ord.lower),ord⟩

theorem old_of_le (hit : old b m a) (lo : u ≤ m) : old b u a :=
  dvd_trans (pow_dvd_pow _ lo) hit

theorem approach (pos : 0 < b) (one : old b m x) (two : old b m y)
    (same : x%2^horizon b=y%2^horizon b) (room : u+horizon b ≤ m) :
    (2:ℤ)^u ∣ (x:ℤ)-y := by
  have near : (2:ℤ)^horizon b ∣ (x:ℤ)-y := by
    rw [← Nat.cast_ofNat (n:=2),← Nat.cast_pow,← Nat.modEq_iff_dvd]
    exact same.symm
  by_cases eq : (x:ℤ)-y=0
  · simp [eq]
  obtain ⟨i,z⟩ := OrderTwo.exists_of_ne eq
  obtain ⟨v,lt,ord⟩ := derivative_cap pos (old_of_le two (by omega))
  have bound := z.le near
  by_contra bad
  have first : i < u := by
    by_contra! ge
    exact bad (dvd_trans (pow_dvd_pow _ ge) z.lower)
  have extra := dvd_trans (pow_dvd_pow (2:ℤ) (show i+v+1 ≤ m by omega))
    (dvd_sub one two)
  have high := dvd_trans (pow_dvd_pow (2:ℤ) (show i+v+1 ≤ i+i by omega))
    (dvd_trans (by rw [pow_add,sq];exact mul_dvd_mul z.lower z.lower :
       (2:ℤ)^(i+i) ∣ ((x:ℤ)-y)^2) (Window.Settling.remainder (cleared b) y x))
  exact (z.mul ord).upper ((dvd_sub_right extra).mp high)

theorem at_most_degree (size : ∀ a ∈ s, old b m a)
    (apart : Apart h s) (room : 1+(b+1)*h ≤ m) : s.card ≤ b := by
  by_contra! large
  have high (i : ℕ) (past : b+1 ≤ i) : (2:ℤ)^1 ∣ (cleared b).coeff i := by
    rw [coeff_eq_zero_of_natDegree_lt (by rw [(cleared_degree b).2];omega)]
    exact dvd_zero _
  have all := extrapolate (show b+1 ≤ s.card from large) apart high
    (fun x hx => old_of_le (size x hx) room)
  have top := (C_dvd_iff_dvd_coeff _ _).mp all (cleared b).natDegree
  rw [← leadingCoeff,(cleared_degree b).1.leadingCoeff] at top
  exact absurd top (by decide)

theorem count_classes (size : ∀ a ∈ s, old b m a) (room : 1+(b+1)*h ≤ m) :
    (s.image (fun a => a%2^h)).card ≤ b := by
  classical
  let key := fun a : ℕ => a%2^h
  let I := s.image key
  have back (i : ℕ) (hi : i ∈ I) : ∃ a ∈ s, key a=i := mem_image.mp hi
  choose! pick ok using back
  have inj : Set.InjOn pick I := by
    intro i hi j hj same
    exact (ok i hi).2.symm.trans ((congrArg key same).trans (ok j hj).2)
  have apart : Apart h (I.image pick) := by
    intro x hx y hy diff dv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have low := dvd_trans (pow_dvd_pow (2:ℤ) (Nat.le_succ h)) dv
    rw [← Nat.cast_ofNat (n:=2),← Nat.cast_pow,← Nat.modEq_iff_dvd] at low
    have eq := (ok i hi).2.symm.trans (Eq.trans (show key (pick i)=key (pick j) from low.symm) (ok j hj).2)
    exact diff (congrArg pick eq)
  change I.card ≤ b
  rw [← card_image_of_injOn inj]
  refine at_most_degree ?_ apart room
  intro a ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  exact size _ (ok i hi).1

end Stripes.Slide
