import EveryEnding

noncomputable section
namespace Stripes.Frequency
open Density Phase Window.Settling Window.Roots Finset

variable {k a x d D s b c e i N : ℕ}

/-- A seed leaves its left child at zero forever, so a later seed
    with that same ordinary address is impossible. -/
theorem low_forever (lo : a < 2^d) (large : 4 ≤ d)
    (zero : symbol k a d=0) (later : d ≤ i) : symbol k a i=0 := by
  induction i,later using Nat.le_induction with
  | base => exact zero
  | succ j later ih =>
    have now := lo.trans_le (Nat.pow_le_pow_right (by decide) later)
    have pos := positive_right now (large.trans later) k
    have flow := symbol_balance k now
    have le : size k a (j+1) + size k (a+2^j) (j+1) ≤ size k a j :=
      Stripes.split _ _ _
    omega

theorem unique_seed (past : 4 ≤ d) (next : 4 ≤ i) (first : Seed k a d)
    (second : Seed k a i) : d=i := by
  have no {r t : ℕ} (early : 4 ≤ r) (left : Seed k a r) (right : Seed k a t)
      (lt : r < t) : False := by
    have small : a < 2^(r+1) := by have := left.1;rw [pow_succ];omega
    have zero := low_forever small (by omega) left.2.2 lt
    rw [right.2.1] at zero
    contradiction
  exact le_antisymm (le_of_not_gt (no next second first)) (le_of_not_gt (no past first second))

theorem paid_seed (seed : Seed k a d) (right : symbol k (a+2^d) (d+1)=1) :
    loss (cleared k) a d=2 ∧ d < horizon k := by
  have balance := symbol_balance k seed.1
  rw [seed.2.1,seed.2.2,right] at balance
  have big : 2 ≤ size k a d := by omega
  constructor
  · unfold size disk at balance
    unfold loss
    omega
  · by_contra! beyond
    have le : size k a d ≤ 1 := thin_later k beyond _ seed.1
    omega

/-- Cutting the same tree at an intermediate level. -/
theorem cut_level (k d n : ℕ) :
    lost (cleared k) 0 0 (d+n) = lost (cleared k) 0 0 d +
      ∑ a ∈ range (2^d), lost (cleared k) a d n := by
  induction d generalizing n with
  | zero => simp [lost]
  | succ d ih =>
    rw [show d+1+n=d+(n+1) by omega,ih (n+1),ih 1,pow_succ,mul_two,
        sum_range_add,add_assoc,← sum_add_distrib,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro a _
    rw [add_comm (2^d) a]
    simp [lost,add_assoc]

theorem one_level (lo : a < 2^d) (hit : loss (cleared k) a d=2)
    (rest : ∀ x < 2^d, x ≠ a → loss (cleared k) x d=0) :
    lost (cleared k) 0 0 (d+1)=lost (cleared k) 0 0 d+2 := by
  rw [cut_level,Finset.sum_eq_single_of_mem a (mem_range.mpr lo)]
  · simp [lost,hit]
  · intro x mem diff
    simp [lost,rest x (mem_range.mp mem) diff]

/-- All other large seeds are excluded only within the given finite horizon. -/
def Alone (k a s D N : ℕ) : Prop :=
  ∀ i x, D ≤ i → i < N → 2^s ≤ x → Seed k x i → x=a

theorem isolated_count (start : ∀ x < 2^D, Calm k s x D) (base : 4 ≤ D) (width : s ≤ D)
    (after : D ≤ d) (before : d < N) (seed : Seed k a d)
    (paid : symbol k (a+2^d) (d+1)=1) (alone : Alone k a s D N) :
    lost (cleared k) 0 0 N = lost (cleared k) 0 0 D+2 := by
  have precise (i x : ℕ) (ge : D ≤ i) (lt : i < N) (big : 2^s ≤ x)
      (other : Seed k x i) : i=d ∧ x=a := by
    have eq := alone i x ge lt big other
    subst x
    exact ⟨unique_seed (by omega) (by omega) other seed,rfl⟩
  have pre : NoSeed k s D d := by
    intro i x ge lt big other
    have := (precise i x ge (by omega) big other).1
    omega
  have post : NoSeed k s (d+1) N := by
    intro i x ge lt big other
    have := (precise i x (by omega) lt big other).1
    omega
  have atD := calm_levels start base width pre after le_rfl
  have step (x : ℕ) (lo : x < 2^d) (ne : x ≠ a) :=
    calm_step lo (base.trans after) (width.trans after) (atD x lo)
      (fun big other => ne (alone d x after before big other))
  have next : ∀ x < 2^(d+1), Calm k s x (d+1) := by
    intro x low
    rw [pow_succ] at low
    by_cases l : x < 2^d
    · by_cases eq : x=a
      · subst x
        simp [Calm,seed.2.2]
      · exact (step x l eq).2.1
    · by_cases eq : x=a+2^d
      · subst x
        simp [Calm,paid]
      · have lt : x-2^d < 2^d := by omega
        have g := (step _ lt (by omega)).2.2
        rwa [Nat.sub_add_cancel (by omega : 2^d ≤ x)] at g
  rw [calm_plateau next (by omega) (by omega) post before,
      one_level seed.1 (paid_seed seed paid).1 (fun x lo diff => (step x lo diff).1),
      calm_plateau start base width pre after]

theorem exact_plus_two (rule : Scale b s c D e) (rem : k%2^e=b)
    (after : D ≤ d) (seed : Seed k a d) (paid : symbol k (a+2^d) (d+1)=1)
    (alone : Alone k a s D (horizon k)) :
    k-(places k).card = b-(places b).card+2 := by
  obtain ⟨base,start⟩ := agrees_through rule rem
  have sum := isolated_count start rule.1 rule.2.1 after (paid_seed seed paid).2 seed paid alone
  have h := total_loss k
  omega

end Stripes.Frequency
