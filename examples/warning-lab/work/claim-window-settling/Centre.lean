import Dichotomy
namespace Window.Settling
open Window.K Window.Warning Window.Samples Window.Census Window.Cover Window.Block Finset

def curvature3 (z : ℕ) := 3*z^2+5

-- Critical positions lift from one bit depth to the next.
def centre : ℕ → ℕ
  | 0 => 1
  | j+1 =>
    let z := centre j
    if 2^(j+4) ∣ curvature3 z then z else z+2^(j+2)

theorem centre_odd (b : ℕ) : Odd (centre b) := by
  induction b with
  | zero => exact ⟨0,rfl⟩
  | succ b ih =>
    rw [centre]
    dsimp only
    split
    · exact ih
    · rw [Nat.odd_iff] at *
      rw [pow_succ _ (b+1),Nat.add_mul_mod_self_right,ih]

theorem centre_depth (b : ℕ) : 2^(b+3) ∣ curvature3 (centre b) := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [centre]
    dsimp only
    split
    · assumption
    rename_i no
    obtain ⟨w,e⟩ := ih
    have odd : ¬2 ∣ w := by
      intro d
      apply no
      rw [pow_succ _ (b+3),e]
      exact Nat.mul_dvd_mul_left _ d
    have step : curvature3 (centre b+2^(b+2)) =
        curvature3 (centre b)+2^(b+3)*(3*centre b+3*2^(b+1)) := by
      unfold curvature3
      ring
    rw [step,e,←Nat.mul_add,show b+1+3=b+3+1 by omega,pow_succ _ (b+3)]
    apply Nat.mul_dvd_mul_left
    have z := Nat.odd_iff.mp (centre_odd b)
    rw [pow_succ]
    omega

theorem nested (a b : ℕ) (le : a ≤ b) :
    centre a ≡ centre b [MOD 2^(a+2)] := by
  induction b, le using Nat.le_induction with
  | base => exact Nat.ModEq.refl _
  | succ j h ih =>
    rw [centre]
    dsimp only
    split
    · exact ih
    · apply ih.trans
      rw [Nat.modEq_iff_dvd' (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
      exact Nat.pow_dvd_pow _ (by omega)

def signal (b : ℕ) := (along (centre b) 3).2 % 2^b

theorem coherent : Stream signal := by
  intro a b le
  have c := (nested a b le).of_dvd (Nat.pow_dvd_pow 2 (show 1+a ≤ a+2 by omega))
  have h : ways (centre a) 3 % 2^a = ways (centre b) 3 % 2^a := by
    cases a with
    | zero => simp [Nat.mod_one]
    | succ i =>
      have e := (Lift.trace_iff 1 3 i _ _ (by decide) (by decide)).mpr c
      exact congrFun e 0
  rw [Nat.ModEq,signal,signal,along_exact,along_exact,Nat.mod_mod,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ le)]
  exact h

theorem cubic (n : ℕ) :
    6*(ways n 3 : ℤ) = (n:ℤ)^3+5*n+6 := by
  have h (j : ℕ) := congrArg (fun x : ℕ => (x:ℤ)) (adjacent n j)
  have a := h 0
  have b := h 1
  have c := h 2
  norm_num [K.choose] at a b c
  rw [increment n 2,increment n 1,one_count]
  push_cast
  linear_combination ((n:ℤ)^2-1)*a + ((n:ℤ)+1)*b + 2*c

theorem cast_twos (d : ℕ) (n : ℤ) :
    (2:ℤ)^d ∣ n ↔ 2^d ∣ n.natAbs := by
  have h := Int.natCast_dvd (m:=2^d) (n:=n)
  push_cast at h
  exact h

theorem odd_remove (d a : ℕ) (odd : Odd a) (n : ℤ) :
    (2:ℤ)^d ∣ n*a ↔ (2:ℤ)^d ∣ n := by
  rw [cast_twos,cast_twos,Int.natAbs_mul,Int.natAbs_natCast]
  exact ((Nat.coprime_two_left.mpr odd).pow_left d).dvd_mul_right

theorem square_depth (b : ℕ) (z : ℤ) :
    (2:ℤ)^(b+1) ∣ z^2 ↔ (2:ℤ)^(b/2+1) ∣ z := by
  rw [cast_twos,cast_twos,Int.natAbs_pow]
  by_cases eq : z.natAbs=0
  · simp [eq]
  obtain ⟨t,val⟩ := depth_exists z.natAbs (by omega)
  obtain ⟨w,odd,e⟩ := depth_form val
  have pow : HasDepth (z.natAbs^2) (2*t) := by
    rw [e,mul_pow,←pow_mul,Nat.mul_comm t]
    exact depth_mul_odd _ _ odd.pow
  rw [depth_at pow,depth_at val]
  omega

end Window.Settling
