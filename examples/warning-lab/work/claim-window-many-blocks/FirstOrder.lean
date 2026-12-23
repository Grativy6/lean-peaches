import RowsPerBlock
noncomputable section
namespace Window.Many
open Finset Window.High Window.Block Window.K Window.Warning

variable {x y i g a j z : ℕ}

/-- On one residue class the leading coefficient is independent of the two inputs. -/
def Stable (g i p : ℕ) (f : ℕ → R) := ∃ c : R, ∀ x y, LaneAt g i x → LaneAt g i y →
  ∃ b : R, (2:R)^p*(f x-f y)=((x:R)-y)*(c+2*b)

theorem same_low (hi : a<window g) (v : x≡y [MOD window g]) :
    (2:R)∣(x.choose a:R)-y.choose a := by
  have e := dvd_trans ((cast_same (g+1) x y).mpr v) (shift_choose hi x y)
  rw [pow_succ] at e
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ two_ne)).mp e

theorem low_shift (p : 0 < i) (Y : LaneAt g i y) (hi : a<window g) :
    (2:R)∣((y-1).choose a:R)-(i-1).choose a :=
  same_low hi (Y.2.sub (p.trans_le Y.1) p (Nat.ModEq.refl _))

theorem rising_one (p : 0 < z) (v : window g∣z) (hi : a<window g) :
    Block.One ((z-1).choose a:R) := by
  have dv : 2^(g+1) ∣ z-1+1 := by rwa [Nat.sub_add_cancel p]
  have h := run_one _ _ _ dv hi
  rw [run_choose _ _ _ dv hi,choose_eq] at h
  have e := (negative_one a).mul h
  rwa [←mul_assoc,←pow_add,←two_mul,pow_mul,neg_one_sq,one_pow,one_mul] at e

def partG (g j : ℕ) := part ((2:R)^g) j

theorem unit_digit (p : 0 < j) (hi : j<window g) (v : window g∣z) :
    ∃ b : R, 2^g*(z.choose j:R)=(z:R)*(partG g j+2*b) := by
  by_cases e : z=0
  · subst z;exact ⟨0,by simp [Nat.choose_eq_zero_of_lt p]⟩
  have h := Nat.add_one_mul_choose_eq (z-1) (j-1)
  rw [Nat.sub_add_cancel (by omega : 1≤z),Nat.sub_add_cancel p] at h
  have H := congrArg (fun m : ℕ => (m:R)) h
  simp only [Nat.cast_mul] at H
  have f : (j:R)*partG g j=(2:R)^g :=
    part_mul (small_dvd j g (fun d => hi.not_ge (Nat.le_of_dvd p d)))
  obtain ⟨b,B⟩ := rising_one (by omega : 0<z) v (show j-1<window g by omega)
  refine ⟨partG g j*b,?_⟩
  rw [←f]
  linear_combination -partG g j*H+z*partG g j*B

def entryG (g i a j : ℕ) : R := partG g j * ((i-1).choose (a-j):R)

theorem term_digit (pi : 0 < i) (Y : LaneAt g i y)
    (hi : a<window g) (p : 0 < j) (le : j≤a) (v : window g∣z) :
    ∃ b : R, 2^g*((z.choose j:R)*(y-1).choose (a-j)) =
      (z:R)*(entryG g i a j+2*b) := by
  obtain ⟨c,C⟩ := unit_digit p (le.trans_lt hi) v
  obtain ⟨b,B⟩ := low_shift pi Y (show a-j<window g by omega)
  refine ⟨c*((y-1).choose (a-j):R)+partG g j*b,?_⟩
  rw [←mul_assoc,C,entryG]
  linear_combination z*partG g j*B

theorem up_digit (pi : 0 < i) (Y : LaneAt g i y)
    (hi : a<window g) (v : window g∣z) :
    ∃ b : R, 2^g*(((z+(y-1)).choose a:R)-(y-1).choose a) =
      (z:R)*((∑ j ∈ range a, entryG g i a (j+1))+2*b) := by
  rw [Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ',Nat.choose_zero_right,one_mul,Nat.sub_zero,
    Nat.cast_add,add_sub_cancel_right,Nat.cast_sum,Finset.mul_sum]
  choose! B E using fun j (h : j<a) => term_digit pi Y hi (Nat.succ_pos j) h v
  refine ⟨∑ j ∈ range a, B j,?_⟩
  rw [Finset.mul_sum,←sum_add_distrib,Finset.mul_sum]
  exact sum_congr rfl fun j hj => by rw [Nat.cast_mul];exact E j (mem_range.mp hj)

theorem stable_choose (pi : 0 < i) (hi : a<window g) :
    Stable g i g (fun x => ((x-1).choose a:R)) := by
  let c := ∑ j ∈ range a, entryG g i a (j+1)
  have directed (x y : ℕ) (X : LaneAt g i x) (Y : LaneAt g i y) (ge : y≤x) :
      ∃ b : R, 2^g*(((x-1).choose a:R)-(y-1).choose a)=((x:R)-y)*(c+2*b) := by
    have v : window g ∣ x-y := (Nat.modEq_iff_dvd' ge).mp (Y.2.trans X.2.symm)
    have h := up_digit pi Y hi v
    rwa [show x-y+(y-1)=x-1 by have := Y.1;omega,Nat.cast_sub ge] at h
  refine ⟨c,fun x y X Y => ?_⟩
  rcases le_total y x with e|e
  · exact directed x y X Y e
  obtain ⟨b,B⟩ := directed y x Y X e
  exact ⟨b,by linear_combination -B⟩

theorem stable_signed (pi : 0 < i) (hi : a<window g) :
    Stable g i g (fun x => signed (x-1) a) := by
  obtain ⟨c,C⟩ := stable_choose pi hi
  refine ⟨(-1:R)^a*c, fun x y X Y => ?_⟩
  obtain ⟨b,B⟩ := C x y X Y
  refine ⟨(-1:R)^a*b,?_⟩
  dsimp only at B ⊢
  rw [signed,signed]
  linear_combination (-1:R)^a*B

end Window.Many
