import FixedEscape
import SampleWindows

noncomputable section
namespace Stripes.Fixed
open Slide Seven SquareTest Expansion Finset
open Window.Roots (places)

variable {m t s d a w u B : ℕ}

/-- A loss on either start eventually forces a sample larger than any
    prescribed value. Both the ordinary address and its depth may vary. -/
theorem loss_escape (I : ℕ) :
    ∃ T : ℕ, ∀ m ≥ T, ∀ t ≤ 2^(m-1), ∀ b ≤ 1,
    (places (row b m t)).card ≠ row b m t →
    ∃ a i j u d, I < i ∧ Trace m 2 b t a i j u ∧
      4 ≤ d ∧ Frequency.Seed (row b m t) a d := by
  obtain ⟨T,stop⟩ := escapes I
  refine ⟨max 28 T,?_⟩
  intro m late t fit b side loss
  obtain ⟨a,i,j,u,d,tr,start,old,seed⟩ := traced_seed (by omega) side fit loss
  exact ⟨a,i,j,u,d,stop _ (by omega : T ≤ m) _ side _ start
    ⟨t,a,j,u,d,fit,tr,old,seed⟩,tr,old,seed⟩

theorem thin_offset (late : 28 ≤ m) (start : 4+d ≤ s)
    (win : WindowAt m 2 t s) : 2*d*(t%2^(m-s)) < 2^(m-s) := by
  have rule (j : ℕ) (low : 4 ≤ j) : 3*j ≤ 2^j := by
    induction j,low using Nat.le_induction with
    | base => decide
    | succ k _ ih => rw [pow_succ];omega
  have room := rule s (by omega)
  have bound := (Nat.pow_le_pow_right (by decide : 0 < 2) win.limit).trans
    (Nat.log2_self_le (by omega))
  have size : 2*d ≤ 2^s := (Nat.mul_le_pow (by decide : 2≠1) d).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ size)
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left win.edge (Nat.two_pow_pos s))
  rw [SquareTest.margin,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def Close (a d m t : ℕ) := 2*(m:ℤ)*|(↑(d*t:ℕ):ℤ)-↑(a*2^m:ℕ)| < ↑(2^m:ℕ)
def NonDyadic (a d : ℕ) := ∀ j : ℕ, ¬d ∣ a*2^j

theorem close_block (late : 28 ≤ m) (limit : s ≤ m.log2) (close : Close a d m t) :
    2 * |(↑(d*t:ℕ):ℤ)-↑(a*2^m:ℕ)| < (↑(2^(m-s):ℕ):ℤ) := by
  have high := (Nat.pow_le_pow_right (by decide : 0 < 2) limit).trans
    (Nat.log2_self_le (by omega))
  have big : s ≤ m := by have := (covers late).2;omega
  have eq : (↑(2^s:ℕ):ℤ)*↑(2^(m-s):ℕ)=↑(2^m:ℕ) := by
    rw [← Nat.cast_mul,← pow_add,Nat.add_sub_of_le big]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (↑(2^s:ℕ):ℤ) by positivity)
  rw [eq,mul_left_comm,← mul_assoc]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by omega : 2*(↑(2^s:ℕ):ℤ) ≤ 2*m)
    (abs_nonneg _)) close

theorem separated (positive : 0<d) (live : 0<u) (span : 0<B)
    (form : t=B*w+u) (tiny : 2*d*u < B)
    (close : 2 * |(↑(d*t:ℕ):ℤ)-↑(a*B:ℕ)| < (B:ℤ)) : d ∣ a ∧ a*B < d*t := by
  have plus : ((↑(d*t:ℕ):ℤ)-↑(a*B:ℕ)) = ↑(d*u:ℕ)+((d:ℤ)*w-(a:ℤ))*B := by
    rw [form]
    push_cast
    ring
  have size : ((d:ℤ)*w-(a:ℤ))*B=(↑(d*t:ℕ):ℤ)-↑(a*B:ℕ)-↑(d*u:ℕ) := by omega
  have bound : |((d:ℤ)*w-(a:ℤ))*B| < B := by
    rw [size]
    have lt : 2*(d*u) < B := by rwa [← mul_assoc]
    have lhs := abs_le.mp (le_refl |(↑(d*t:ℕ):ℤ)-↑(a*B:ℕ)|)
    rw [abs_lt]
    omega
  rw [abs_mul,abs_of_nonneg (show (0:ℤ) ≤ B by omega)] at bound
  have small : |(d:ℤ)*w-a| < 1 := by
    apply lt_of_mul_lt_mul_right _ (show (0:ℤ) ≤ B by omega)
    rwa [one_mul]
  rw [abs_lt] at small
  have eq : a=d*w := by
    have : (a:ℤ)=(d:ℤ)*w := by omega
    exact_mod_cast this
  refine ⟨⟨w,eq⟩,?_⟩
  rw [eq,form,mul_add,mul_assoc d w,mul_comm w B]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos positive live)

theorem avoids (late : 28 ≤ m) (pos : 0 < d) (start : 4+d ≤ s)
    (win : WindowAt m 2 t s) (close : Close a d m t) :
    d ∣ a*2^s ∧ a*2^m < d*t := by
  have big : s ≤ m := by have := win.limit;have := (covers late).2;omega
  have eq : a*2^m=a*2^s*2^(m-s) := by
    rw [mul_assoc,← pow_add,Nat.add_sub_of_le big]
  have hit := close_block late win.limit close
  rw [eq] at hit ⊢
  exact separated pos win.pos (Nat.two_pow_pos _) (Nat.div_add_mod t _).symm
    (thin_offset late start win) hit

/-- One threshold works for all numerators over the prescribed denominator.
    The lower side includes equality, even for dyadic slopes. -/
theorem rational_windows (pos : 0 < d) :
    ∃ T : ℕ, ∀ m ≥ T, ∀ t ≤ 2^(m-1), ∀ a,
      Close a d m t → (NonDyadic a d ∨ d*t ≤ a*2^m) → Full m t := by
  obtain ⟨T,go⟩ := loss_escape (2^(4+d))
  refine ⟨max T 28,?_⟩
  intro m later t fit a close admitted
  have both (b : ℕ) (small : b ≤ 1) : (places (row b m t)).card=row b m t := by
    by_contra bad
    obtain ⟨x,i,j,u,h,large,tr,_⟩ := go m (by omega) t fit b small bad
    have lo := (Nat.le_log2 (show i≠0 from (Nat.zero_lt_of_lt large).ne')).mpr large.le
    have start : 2^2 ≤ i := (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : 2 ≤ 4+d)).trans large.le
    have reach : t ≤ extent m 2 := by rwa [half_range tr.late]
    obtain ⟨div,cross⟩ := avoids tr.late pos lo (tr.window start reach) close
    exact admitted.elim (fun nd => nd _ div) (fun le => cross.not_ge le)
  exact ⟨by simpa [row] using both 0 (by decide),by simpa [row,add_comm] using both 1 (by decide)⟩

end Stripes.Fixed
