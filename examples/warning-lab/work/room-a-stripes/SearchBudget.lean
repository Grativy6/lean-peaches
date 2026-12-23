import PrunedCount

noncomputable section
namespace Stripes.Density
open Window.Roots
open scoped Classical

/-- Number of potentially expanding nodes strictly above level q.
    A traversal starting at the root can omit still more of these. -/
def work (k N h : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => work k N h n + (frontier k N h n).card

theorem early_work (k N h n : ℕ) (early : n ≤ h) :
    work k N h n+1 ≤ 2^n := by
  induction n with
  | zero => simp [work]
  | succ n ih =>
    have cap := ih (by omega)
    have enough : (frontier k N h n).card ≤ 2^n :=
      (Finset.card_filter_le _ _).trans (Finset.card_range _).le
    rw [work,pow_succ]
    omega

theorem work_bound {k N h : ℕ} (single : k < 2^N) (large : 4 ≤ h)
    (small : tri N < 2^h) (q : ℕ) :
    work k N h q+1 ≤ 2^h + (q-h)*(2*allowance N h + 1) := by
  rcases le_total q h with e|e
  · exact (early_work _ _ _ _ e).trans ((Nat.pow_le_pow_right (by decide) e).trans
      (Nat.le_add_right _ _))
  induction q,e using Nat.le_induction with
  | base => simpa using early_work k N h h le_rfl
  | succ i past ih =>
    have here := width single large small past
    rw [work,Nat.succ_sub past,Nat.succ_mul]
    omega

theorem short_two {d : ℕ} (large : 64 < d) :
    short d ≤ 2*Nat.clog 2 d ∧ short d ≤ d ∧ 2^short d ≤ d*(d+1) := by
  obtain ⟨lo,fits,low,_⟩ := big d large
  have len : (tri d).log2 < 2*Nat.clog 2 d := by
    rw [Nat.log2_eq_log_two]
    apply Nat.log_lt_of_lt_pow _ fits
    have h := tri_mono (show 5 ≤ d by omega)
    have : tri 5=15 := by decide
    omega
  have bound : short d ≤ 2*Nat.clog 2 d := max_le lo len
  refine ⟨bound,bound.trans low,?_⟩
  have size := tri_mono (show 64 ≤ d by omega)
  have : tri 64=2080 := by decide
  have four : 4 ≤ (tri d).log2 := (Nat.le_log2 (by omega : tri d ≠ 0)).mpr (by omega)
  rw [short,max_eq_right (by omega),pow_succ]
  have enough := Nat.log2_self_le (by omega : tri d ≠ 0)
  unfold tri at *
  omega

theorem linear_width {k N d : ℕ} (single : k < 2^N) (large : 64 < N)
    (later : short N ≤ d) : (frontier k N (short N) d).card ≤ 10*N+1 := by
  have w := width single (short_fits N).1 (short_fits N).2 later
  apply w.trans
  obtain ⟨shorter,le,_⟩ := short_two large
  have sq := (big N large).2.2.2
  have cap := Nat.pow_le_pow_left shorter 2
  unfold allowance tri
  have e : short N * (short N+1) = short N ^ 2 + short N := by ring
  have f : (2*Nat.clog 2 N)^2 = 4*(Nat.clog 2 N)^2 := by ring
  omega

end Stripes.Density
