import Frequency19
namespace Window.Nineteen
open Window.Fold Window.PrimeBand Window.Growing

/-- A precision-limited test. The calculation never has to construct 2^b. -/
def head (b d : ℕ) := scale*(Nat.powMod 2 b (19^d):ℤ)
def light : ℕ → ℤ → Bool
  | 0,_ => true
  | 1,w => decide (19∣w ∨ digit w∈bright)
  | d+2,w => if 19∣w then decide (361∣w) && light d (w/361) else decide (digit w∈bright)

def check (b : ℕ) : ℕ → Bool
  | 0 => true
  | d+1 => decide (b%18≠17) &&
      (decide (b%18≠5) || light (d+1) (Q (head b (d+1))))

theorem read_head (b d : ℕ) : head b d ≡ left b [ZMOD (19:ℤ)^d] := by
  have v := Int.natCast_modEq_iff.mpr (Nat.mod_modEq (2^b) (19^d))
  rw [head,Nat.powMod_def]
  push_cast at v
  exact v.mul_left _

theorem light_iff (d : ℕ) (w : ℤ) : light d w=true ↔ square d w := by
  induction d using Nat.twoStepInduction generalizing w with
  | zero => exact iff_of_true rfl (all_zero _)
  | one => rw [light,decide_eq_true_eq,single]
  | more d ih _ =>
    rw [light]
    split
    · next h => rw [Bool.and_eq_true,decide_eq_true_eq,ih,square_drop d _ h]
    · next h => rw [decide_eq_true_eq,unit_square h]

theorem square_same {d : ℕ} {x y : ℤ} (e : x ≡ y [ZMOD (19:ℤ)^d]) :
    square d x ↔ square d y :=
  ⟨fun ⟨z,h⟩ => ⟨z,h.trans e⟩,fun ⟨z,h⟩ => ⟨z,h.trans e.symm⟩⟩

theorem check_iff (b d : ℕ) : check b d=true ↔ Attainable 16 (19^d) b := by
  cases d with
  | zero => exact iff_of_true rfl ⟨0,by simp [Nat.ModEq,Nat.mod_one]⟩
  | succ d =>
    rw [check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq,
      light_iff,square_same (stable_Q (read_head _ _)),every_depth,signal]
    exact and_congr Iff.rfl (by tauto)

theorem first_stop {b d : ℕ} (before : check b d=true) (after : check b (d+1)=false) :
    stop b=some (d+1) := by
  have good := (reading _ _).mp ((check_iff _ _).mp before)
  have bad := mt (check_iff b (d+1)).mpr (by simp [after])
  cases e : stop b with
  | none => exact (bad ((all_digits _).mp e _)).elim
  | some j =>
    have t := good _ e
    have u := mt ((first_miss e).1 (d+1)) bad
    rw [show j=d+1 by omega]

theorem verifies_corner {d j : ℕ} (t : ℤ) (low : j<19^d)
    (stationary : curve.slope t ≡ 0 [ZMOD (19:ℤ)^d])
    (fits : input t ≡ head (phase j) (d+2) [ZMOD (19:ℤ)^(d+2)]) :
    spine d=j := by
  have s := (curve.only_center d t).mp stationary
  have a := fits.trans (read_head _ _)
  rw [input,unpack (phase342 _),unscale] at a
  have u := (view_exact d _ _).mp (((at_spine d).symm.trans (curve.stable s).symm).trans a)
  exact u.eq_of_lt_of_lt (chosen _).1 low

end Window.Nineteen
