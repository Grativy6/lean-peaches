import ProductResponse
noncomputable section
namespace Window.Block
open Finset

def highWave (u t x a : ℕ) := wave (2^u*x) t a

theorem start_wave (u t a : ℕ) : highWave u t 0 a = harmonic t a := by
  have h (c i : ℕ) : part 0 (c+(i+1)) = 0 := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega : c+(i+1) ≠ 0) : ((c+(i+1):ℕ):R) ≠ 0)
    rw [part_mul (dvd_zero _),mul_zero]
  simp [highWave,wave,harmonic,run,h]

theorem start_product (u t r a : ℕ) : RowProduct u t r 0 a=1 := by
  have h (c i : ℕ) : part 0 (c+(i+1)) = 0 := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega : c+(i+1) ≠ 0) : ((c+(i+1):ℕ):R) ≠ 0)
    rw [part_mul (dvd_zero _),mul_zero]
  simp [RowProduct,run,h]

theorem more_wave (u t x a : ℕ) :
    highWave u (t+1) x a=highWave u t x (2*a) +
      RowProduct u (t+1) (2^(t+1)) x a * highWave u t x (2*a+1) :=
  wave_double _ _ _

def cross (q u f g : ℕ → R) := fun i => q i*g i+u i*(f i+2*g i)

theorem Smooth.cross {q u f g : ℕ → R}
    (hq : Smooth q) (hu : Smooth u) (hf : Smooth f) (hg : Smooth g) :
    Smooth (Window.Block.cross q u f g) :=
  (hq.mul hg).add (hu.mul (hf.add ((Smooth.constant _).mul hg)))

theorem cross_eq (q u f g : ℕ → R) (a : ℕ) :
    (q a+2*u a)*(f a+2*g a)=q a*f a+2*cross q u f g a := by
  unfold cross
  ring

def correction (x y r s : R) (q u v h f i g : ℕ → R) :=
  fun a => u a*h a + r*y*cross q u f i a + r*x*cross q v f g a + s*q a*f a

theorem smooth_correction (x y r s : R) {q u v h f i g : ℕ → R}
    (hq : Smooth q) (hu : Smooth u) (hv : Smooth v) (hh : Smooth h)
    (hf : Smooth f) (hi : Smooth i) (hg : Smooth g) :
    Smooth (correction x y r s q u v h f i g) :=
  (((hu.mul hh).add ((Smooth.constant _).mul (hq.cross hu hf hi))).add
      ((Smooth.constant _).mul (hq.cross hv hf hg))).add (((Smooth.constant _).mul hq).mul hf)

theorem correction_rule (x y r s : R) (q u v h f i g : ℕ → R) (a : ℕ)
    (e : r*(x+y)=2*s) :
    (q a+2*u a)*(h a+r*y*(f a+2*i a)) + r*x*(q a+2*v a)*(f a+2*g a) =
    q a*h a+2*correction x y r s q u v h f i g a := by
  unfold correction cross
  linear_combination q a*f a*e

theorem can_pair {u t x y : ℕ} (cond : t+3≤u ∨ Even (x+y)) :
    ∃ s : R, 2^(u-t-2)*((x:R)+y)=2*s := by
  rcases cond with large|⟨a,eq⟩
  · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : 1≤u-t-2)) _
  · exact ⟨2^(u-t-2)*a,by rw [←Nat.cast_add,eq,Nat.cast_add];ring⟩

end Window.Block
