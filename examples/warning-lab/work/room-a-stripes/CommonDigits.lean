import FromSixteen
import MaskBits

/- Group the sample sizes by overlapping intervals of forced zeros.
   All bit positions in the statements count from one at the left. -/
noncomputable section
namespace Stripes.Group3
open Slide Expansion SquareTest Stripes.Left
open scoped Classical

variable {m j s t n : ℕ}

def stage : ℕ → ℕ
  | 0 => 7
  | j+1 => 2^(stage j)-(stage j+j+9)

theorem stage_growth (j : ℕ) :
    j+7 ≤ stage j ∧ stage j < stage (j+1) ∧
    stage (j+1)-1+(j+10)+stage j=2^(stage j) := by
  have big (r : ℕ) (hi : 7 ≤ r) : 4*r+10 ≤ 2^r := by
    induction r,hi using Nat.le_induction with
    | base => decide
    | succ a _ ih => rw [pow_succ];omega
  have low (k : ℕ) : k+7 ≤ stage k := by
    induction k with
    | zero => decide
    | succ a ih =>
      have := big (stage a) (by omega)
      rw [stage]
      omega
  have cap := low j
  have := big (stage j) (by omega)
  rw [stage]
  omega

theorem beyond (p : ℕ) : ∃ j, p < stage j := ⟨p,by have := stage_growth p;omega⟩

def levels (m : ℕ) := Nat.find (beyond m.log2)

theorem levels_cut (m : ℕ) : m.log2 < stage (levels m) :=
  Nat.find_spec (beyond m.log2)

theorem levels_need (h : j < levels m) : stage j ≤ m.log2 :=
  le_of_not_gt (Nat.find_min (beyond m.log2) h)

theorem selected (late : 28 ≤ m) (active : j < levels m) :
    1 ≤ stage (j+1)-1 ∧ stage (j+1)-1+(j+10) ≤ m := by
  have bound := (Nat.pow_le_pow_right (by decide : 0 < 2) (levels_need active)).trans
    (Nat.log2_self_le (by omega))
  obtain ⟨_,_,eq⟩ := stage_growth j
  have := (stage_growth (j+1)).1
  omega

theorem locate_stage (above : 7 ≤ s) (below : s ≤ m.log2) :
    ∃ j < levels m, stage j ≤ s ∧ s < stage (j+1) := by
  have build (k : ℕ) (high : s < stage k) : ∃ j < k, stage j ≤ s ∧ s < stage (j+1) := by
    induction k with
    | zero => rw [stage] at high;omega
    | succ j ih =>
      rcases le_or_gt (stage j) s with low|early
      · exact ⟨j,by omega,low,high⟩
      obtain ⟨v,lt,ok⟩ := ih early
      exact ⟨v,by omega,ok⟩
  exact build _ (below.trans_lt (levels_cut _))

def hold (m t : ℕ) := zeros m t 6 7 ∨
  ∃ j < levels m, zeros m t (stage (j+1)-1) (j+10)

theorem nested {d r k : ℕ} (le : s ≤ d) (last : d+k ≤ s+r)
    (start : zeros m t s r) : zeros m t d k := by
  have div := pow_dvd_pow 2 (by omega : m-d ≤ m-s)
  have small := Nat.mod_le (t % 2^(m-s)) (2^(m-d))
  rw [Nat.mod_mod_of_dvd _ div] at small
  exact small.trans_lt (start.trans_le (Nat.pow_le_pow_right (by decide)
    (by omega : m-s-r ≤ m-d-k)))

theorem late_zeros (late : 28 ≤ m) (win : WindowAt m 2 t s) :
    zeros m t s (2^s-2*s) := by
  have high := (Nat.pow_le_pow_right (by decide : 0 < 2) win.limit).trans
    (Nat.log2_self_le (by omega))
  have low := Nat.mul_le_pow (by decide : 2 ≠ 1) s
  rw [zeros,show m-s-(2^s-2*s)=m+s-2^s by omega]
  exact win.edge

theorem falls_in (late : 28 ≤ m) (win : WindowAt m 2 t s) (start : 5 ≤ s) :
    hold m t := by
  have za := late_zeros late win
  by_cases short : s ≤ 6
  · have ha := Nat.pow_le_pow_right (by decide : 0 < 2) start
    exact Or.inl (nested short (by omega : 6+7 ≤ s+(2^s-2*s)) za)
  obtain ⟨j,early,lo,hi⟩ := locate_stage (by omega) win.limit
  have trans (a b : ℕ) (le : a ≤ b) : 2^a+b ≤ 2^b+a := by
    induction b,le using Nat.le_induction with
    | base => omega
    | succ b _ ih => rw [pow_succ];have := Nat.two_pow_pos b;omega
  have enough := trans _ _ lo
  have edge := (stage_growth j).2.2
  exact Or.inr ⟨j,early,nested (by omega) (by omega) za⟩

/-- A one in each requested window is sufficient for both full counts. -/
theorem must_hold (late : 28 ≤ m) (fit : t ≤ 2^(m-1)) (loss : ¬Full m t) : hold m t := by
  by_contra no
  have lim : t ≤ extent m 2 := by rwa [half_range late]
  have both (b : ℕ) (small : b ≤ 1) :
      (Window.Roots.places (row b m t)).card=row b m t := by
    by_contra failed
    obtain ⟨a,i,z,u,d,tr,start,_⟩ := from_sixteen late small fit failed
    have large := (Nat.le_log2 (by omega : i≠0)).mpr (by omega : 2^4 ≤ i)
    apply no
    rcases large.eq_or_lt with eq|gt
    · have short := second_strip tr (by omega) lim eq.symm
      exact Or.inl (nested (by decide : 4 ≤ 6) (by decide : 6+7 ≤ 4+9) short)
    exact falls_in late (tr.window (by omega) lim) gt
  exact loss ⟨by simpa [row] using both 0 (by decide),by simpa [row,add_comm] using both 1 (by decide)⟩

end Stripes.Group3
