import ReadView

noncomputable section
namespace Stripes.View
open Density Finset
open scoped Classical

variable {k a d h D : ℕ}

/-- Number of index queries per input, with the root counted once.
    Building the lists requires only answers already obtained. -/
def reads (k D h : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => reads k D h d + (ask k D h (d+1)).card

theorem inside (mem : a ∈ ask k D h d) : a < 2^d := by
  cases d with
  | zero => simp only [ask,mem_singleton] at mem;omega
  | succ d =>
    rw [pow_succ]
    rcases mem_union.mp mem with l|r
    · have := mem_range.mp (mem_filter.mp l).1
      omega
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp r
      have := mem_range.mp (mem_filter.mp hx).1
      omega

theorem reads_le_full (k D h d : ℕ) : reads k D h d+1 ≤ 2^(d+1) := by
  induction d with
  | zero => simp [reads]
  | succ d ih =>
    have sub : ask k D h (d+1) ⊆ range (2^(d+1)) :=
      fun _ mem => mem_range.mpr (inside mem)
    have next := card_le_card sub
    rw [card_range] at next
    rw [reads,pow_succ 2 (d+1)]
    omega

theorem count (k : ℕ) (large : 4 ≤ h) (fit : tri D < 2^h) (le : d ≤ D) :
    reads k D h d+1 ≤ 2^(h+1)+(d-h)*(4*cost D h+2) := by
  induction d with
  | zero => exact (reads_le_full _ _ _ _).trans (by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 0+1 ≤ h+1)
      omega)
  | succ d ih =>
    by_cases early : d < h
    · exact (reads_le_full _ _ _ _).trans (by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d+1+1 ≤ h+1)
        omega)
    have wider := next_width k large fit (by omega : h ≤ d) le
    have last := ih (by omega)
    rw [reads,show d+1-h=d-h+1 by omega,Nat.succ_mul]
    omega

/-- The number of queried disks grows at most quadratically in
    depth, independently of the size of either polynomial. -/
theorem quadratic (k : ℕ) (tall : 64 < D) :
    let h := 2*Nat.clog 2 D
    4 ≤ h ∧ tri D < 2^h ∧ reads k D h D ≤ 30*D^2 := by
  let m := Nat.clog 2 D
  have pred : 2^(m-1) < D := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < D)
  obtain ⟨large,fit,le,sq⟩ := big D tall
  change 4 ≤ 2*m ∧ tri D < 2^(2*m) ∧ reads k D (2*m) D ≤ 30*D^2
  refine ⟨large,fit,?_⟩
  have bound := count k large fit le_rfl
  have power : 2^m ≤ 2*D := by
    rw [show m=m-1+1 by dsimp [m] at *;omega,pow_succ]
    omega
  have init : 2^(2*m+1) ≤ 8*D^2 := by
    rw [pow_succ,mul_comm 2 m,pow_mul]
    nlinarith [Nat.pow_le_pow_left power 2]
  have amt : cost D (2*m) ≤ 5*D := by
    have exact : 2*m*(2*m+1)=4*m^2+2*m := by ring
    change m^2 ≤ D at sq
    change 2*m ≤ D at le
    unfold cost tri
    omega
  have step : (D-2*m)*(4*cost D (2*m)+2) ≤ D*(20*D+2) :=
    Nat.mul_le_mul (Nat.sub_le _ _) (by omega)
  change reads k D (2*m) D+1 ≤ 2^(2*m+1)+(D-2*m)*(4*cost D (2*m)+2) at bound
  nlinarith only [init,step,bound,tall]

theorem at47 (k : ℕ) : reads k 47 11 47 ≤ 28359 := by
  have h := count k (by decide : 4 ≤ 11) (by decide : tri 47 < 2^11) le_rfl
  exact Nat.le_of_succ_le_succ (h.trans (by decide))

end Stripes.View
