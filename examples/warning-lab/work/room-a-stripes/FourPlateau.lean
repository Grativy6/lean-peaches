import StableLayer
import FiftyTwo

noncomputable section
namespace Stripes.Frequency
open Stripes.Tree Density Window.Settling Window.Roots Phase

variable {k a d N : ℕ}

theorem settled_tree (p : Cover) (rem : k%2^52=K)
    (old : valid K a d p) (new : widen a d p) (guarded : Guarded k N) (above : 55 ≤ N) :
    d ≤ 55 ∧ Settled k N a d (tally a d p).1 (tally a d p).2 := by
  induction p generalizing a d with
  | leaf c v code H x =>
    rw [valid] at old
    simp only [widen,Bool.or_eq_true,decide_eq_true_eq] at new
    rw [tally]
    rcases new with ok|⟨rfl,rfl,e,t⟩
    · exact stable_leaf rem old ok guarded above
    · simp only [e,t]
      exact stable_leaf rem replacement.1 replacement.2 guarded above
  | fork l r ihl ihr =>
    rw [valid,Bool.and_eq_true] at old
    rw [widen,Bool.and_eq_true] at new
    obtain ⟨lt,left⟩ := ihl old.1 new.1
    have right := (ihr old.2 new.2).2
    rw [tally]
    exact ⟨by omega,merge (by omega) left right⟩

/-- Uniform over the full 52-bit class, even when k is much larger
    than all the address widths in the original certificate. -/
theorem four_until_seed (rem : k%2^52=K) (above : 55 ≤ N)
    (safe : Guarded k N) : lost (cleared k) 0 0 N = 4 := by
  have flow := (settled_tree _ rem Example.part0d0_ok whole safe above).2
  rw [Example.totals,Settled,Nat.sub_zero] at flow
  have root : size k 0 0 = k := by
    simpa [size,disk,onDisk] using
      ((Parity.monic_degree (cleared_degree k).1).trans (cleared_degree k).2)
  have ct : samples k 0 0=k+1 := by simp [samples,rank]
  rw [root,ct] at flow
  dsimp only at flow
  omega

theorem four_plateau (rem : k%2^52=1082027908414798)
    (above : 55 ≤ N) (below : N ≤ 22076468761620) :
    lost (cleared k) 0 0 N = 4 :=
  four_until_seed rem above (before_large k N below)

/-- Any deficit strictly above four entails a new index-two parent
    at a large address before the original resultant horizon. -/
theorem extra_seed (rem : k%2^52=1082027908414798)
    (more : (places k).card+4 < k) :
    ∃ i b, 22076468761620 ≤ i ∧ i < horizon k ∧ 2^50 ≤ b ∧ Seed k b i := by
  have all := total_loss k
  let M := max 55 (horizon k)
  have upper := lost_mono k 0 0 (le_max_right 55 (horizon k))
  have bad : ¬Guarded k M := by
    intro ok
    have h := four_until_seed rem (le_max_left 55 (horizon k)) ok
    omega
  unfold Guarded at bad
  push Not at bad
  obtain ⟨i,b,lt,big,seed⟩ := bad
  have late := seed_depth seed big
  unfold M at lt
  exact ⟨i,b,late,by omega,big,seed⟩

theorem exact_unless_seed (rem : k%2^52=1082027908414798)
    (safe : Guarded k (horizon k)) : (places k).card+4 = k := by
  apply le_antisymm (four_at_52 rem)
  by_contra! more
  obtain ⟨i,b,_,lt,big,h⟩ := extra_seed rem more
  exact safe i b lt big h

end Stripes.Frequency
