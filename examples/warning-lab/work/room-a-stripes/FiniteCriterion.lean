import AlwaysSimple
import EvenConditional
import ExactSplit

noncomputable section
namespace Stripes.Phase
open Window.Roots Window.Settling Window.Block Stripes.Parity Polynomial

/-- The order in the integer resultant plus one. -/
def horizon (k : ℕ) := (testNumber k 0).natAbs.trailingZeros + 1

theorem thin_by_horizon (k : ℕ) : Thin (cleared k) (horizon k) := by
  intro a _
  cases k with
  | zero =>
    apply (ordinary_bound _).trans
    simp [cleared,onDisk]
  | succ k =>
    by_contra! big
    obtain ⟨x,y⟩ := double_price big
    have near : Near (k+1) 0 (horizon (k+1)) a := ⟨by simpa using x,y⟩
    have d := near_divides (Nat.succ_pos k) near
    rw [cast_twos] at d
    exact (true_depth (Int.natAbs_pos.mpr (nonzero_test _))).2 d

/-- Sum all local losses strictly above the stated frontier. -/
def lost (P : ℤ[X]) (a d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => loss P a d + lost P a (d+1) n + lost P (a+2^d) (d+1) n

theorem accounting {P : ℤ[X]} {n : ℕ} (last : Thin P n) :
    (points P).card + lost P 0 0 n = degree2 P := by
  have go (b a d : ℕ) (total : d+b=n) (small : a < 2^d) :
      (points (onDisk a d P)).card + lost P a d b = degree2 (onDisk a d P) := by
    induction b generalizing d a with
    | zero =>
      have same : d=n := by omega
      rw [same] at small ⊢
      rw [lost,add_zero,exact_at_one (last a small)]
    | succ b ih =>
      have l := ih a (d+1) (by omega) (by rw [pow_succ];omega)
      have r := ih (a+2^d) (d+1) (by omega) (by rw [pow_succ];omega)
      have step := split P a d
      rw [lost,exact_step,loss]
      simp only [nesting,mul_zero,add_zero,mul_one]
      omega
  simpa [onDisk] using go n 0 0 (by omega) (by decide)

theorem total_loss (k : ℕ) :
    (places k).card + lost (cleared k) 0 0 (horizon k) = k := by
  have eq := accounting (thin_by_horizon k)
  rw [monic_degree (cleared_degree k).1,(cleared_degree k).2] at eq
  exact eq

theorem witness_of_lost (P : ℤ[X]) {a d n : ℕ}
    (small : a < 2^d) (pos : 0 < lost P a d n) :
    ∃ i b : ℕ, i < d+n ∧ b < 2^i ∧ 2 ≤ loss P b i := by
  induction n generalizing a d with
  | zero => rw [lost] at pos;omega
  | succ n ih =>
    rw [lost] at pos
    by_cases high : 2 ≤ loss P a d
    · exact ⟨d,a,by omega,small,high⟩
    have z : loss P a d=0 := by
      have one := loss_zero_or_two_le P a d
      dsimp only at one
      unfold loss at high ⊢
      omega
    rw [show d+n.succ=d.succ+n by omega]
    by_cases left : 0 < lost P a (d+1) n
    · exact ih (a:=a) (d:=d+1) (by rw [pow_succ];omega) left
    exact ih (a:=a+2^d) (d:=d+1) (by rw [pow_succ];omega) (by omega)

/-- Both directions hold for every k. Exhaustion is needed only down to
    the finite resultant bound, with no separate simplicity hypothesis. -/
theorem fewer_iff_split (k : ℕ) :
    (places k).card < k ↔
      ∃ d a : ℕ, d < horizon k ∧ a < 2^d ∧ 2 ≤ loss (cleared k) a d := by
  constructor
  · intro h
    have count := total_loss k
    have p : 0 < lost (cleared k) 0 0 (horizon k) := by omega
    simpa only [zero_add] using witness_of_lost (cleared k) (by decide) p
  · rintro ⟨d,a,_,small,drop⟩
    have gap := drop.trans (loss_le (cleared k) small)
    unfold Stripes.gap at gap
    rw [monic_degree (cleared_degree k).1,(cleared_degree k).2] at gap
    change 2 ≤ k-(places k).card at gap
    omega

/-- Only the explicit symbol and finite class hypotheses remain here. -/
theorem even_of_evidence {k : ℕ} {S : ℕ → ℕ → ℕ}
    (e : Evidence (cleared k) k S) (small : k < 2^72) :
    Even (k-(places k).card) :=
  even_when_simple e small (fun z => simple_in_domain k z)

end Stripes.Phase
