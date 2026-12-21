import Half
import CanPay

/- The executable integer table normalized by the original budget
   is a full Flow.Law. Its last occupied new row is the latest
   possible with the same denominator. -/
noncomputable section
namespace IntegerLaw
open Pattern Flow Units Earned TwoEnds Half
variable {D J : ℕ}

def rates (D : ℕ) : Rates := fun n r => (book D n r:ℝ)/D

theorem law (p : 0<D) : Law (rates D) := by
  have pos : (0:ℝ)<D := by exact_mod_cast p
  refine ⟨?_,fun _ _ _ => div_nonneg (Nat.cast_nonneg _) pos.le,(transport _).mpr ?_⟩
  · exact div_self pos.ne'
  intro n i l
  unfold IntegerLaw.rates
  rw [Half.balance D n i l,Nat.cast_add,add_div]

theorem cases (p : 0<D) (n i : ℕ) : D*rates D n i = (book D n i:ℝ) :=
  mul_div_cancel₀ _ (by exact_mod_cast p.ne')

theorem counted_all (p : 0<D) (n : ℕ) : counted (rates D) n D :=
  ⟨p,fun i _ => ⟨_,cases p n i⟩⟩

theorem positive (p : 0<D) (n i : ℕ) : 0<rates D n i ↔ 0<book D n i := by
  have pos : (0:ℝ)<D := by exact_mod_cast p
  rw [IntegerLaw.rates,lt_div_iff₀ pos,zero_mul]
  norm_cast

theorem fires (p : 0<D) (n : ℕ) : 0<rates D (n+1) (n+1) ↔ 2^n ≤ D :=
  (positive p _ _).trans (Half.when D n)

theorem maximal (p : 0<D) (w : Rates) (h : Law w) (n : ℕ) (c : counted w (n+1) D)
    (move : 0<w (n+1) (n+1)) : 0<rates D (n+1) (n+1) := by
  have cost := CanPay.necessary (N:=0) (d:=n) h
    (by simpa only [zero_add] using c) (by simpa only [zero_add] using move) 0 le_rfl
  rw [h.start,mul_one] at cost
  exact (fires p _).mpr (by exact_mod_cast cost)

theorem last (p : 0<D) : stops (rates D) (D.log2+1) := by
  refine ⟨by omega,(fires p _).mpr ((Nat.le_log2 p.ne').mp le_rfl),?_⟩
  intro n l
  have gone := (Nat.log2_lt p.ne').mp (show D.log2<n from l)
  exact le_antisymm (not_lt.mp (fun u => gone.not_ge ((fires p _).mp u)))
    ((law p).nonneg _ _ le_rfl)

theorem band (p : 0<D) :
    stops (rates D) (J+1) ↔ 2^J ≤ D ∧ D<2^(J+1) := by
  rw [← Nat.log2_eq_iff p.ne']
  exact ⟨fun e => Nat.succ.inj (only_one (last p) e),fun e => e ▸ last p⟩

end IntegerLaw
