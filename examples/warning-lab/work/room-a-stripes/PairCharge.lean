import NoEarlyPairs

noncomputable section
namespace Stripes.Mass
open Finset Density Frequency Flow Phase Window.Settling Window.Roots
open scoped Classical

variable {k b a D d R g j : ℕ}

/-- Later degrees are at most two. A drop of one is impossible. -/
theorem only_pairs (ok : Start k b D g R) (ge : R ≤ d) (lo : a < 2^d) :
    loss (cleared k) a d=0 ∨ loss (cleared k) a d=2 := by
  have cap := later ok ge a lo
  have step := loss_zero_or_two_le (cleared k) a d
  dsimp only at step
  unfold size disk at cap
  unfold loss
  omega

theorem even_step (ok : Start k b D g R) (ge : R ≤ d) :
    Even (level d (fun a => loss (cleared k) a d)) := by
  have all (s : Finset ℕ) (low : ∀ a ∈ s, a < 2^d) :
      Even (∑ a ∈ s, loss (cleared k) a d) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i t absent ih =>
      rw [sum_insert absent]
      refine Even.add ?_ (ih fun j h => low j (mem_insert_of_mem h))
      rw [Nat.even_iff]
      have := only_pairs ok ge (low i (mem_insert_self _ _))
      omega
  exact all _ (fun _ h => mem_range.mp h)

theorem count_even (ok : Start k b D g R) (ge : R ≤ d) :
    ∃ p, spent k d=spent k R+2*p := by
  induction d,ge using Nat.le_induction with
  | base => exact ⟨0,by omega⟩
  | succ d ge ih =>
    obtain ⟨p,h⟩ := ih
    obtain ⟨v,eq⟩ := even_step ok ge
    exact ⟨p+v,by rw [spent_step,eq,h];omega⟩

def charged (k g R : ℕ) := events k (2^g) 2 R (max R (horizon k))

theorem seed_of_charge (ok : Start k b D g R) (mem : a ∈ charged k g R) :
    2^g ≤ a ∧ a ≤ k ∧ ∃ d ≥ R, Seed k a d := by
  obtain ⟨_,i,lo,_,term⟩ := mem_filter.mp mem
  have inside := (event_short term).1
  have atMost := later ok lo _ term.1
  have eq := symbol_eq (k:=k) term.1
  rw [samples,ite_eq_left inside] at eq
  have low := term.2.2.1
  exact ⟨term.2.1,inside,i,lo,term.1,by omega,term.2.2.2⟩

theorem pair_charge (ok : Start k b D g R) :
    ∃ p ≤ (charged k g R).card,
      k-(places k).card=b-(places b).card+2*p := by
  let N := max R (horizon k)
  have ge : R ≤ N := le_max_left _ _
  obtain ⟨p,cost⟩ := count_even ok ge
  have bound := total_cost k (ok.depth.trans ok.time) ge
    (Nat.pow_le_pow_right (by decide : 0 < 2) (ok.width.trans ok.time))
  rw [no_pool ok] at bound
  have first := original ok
  have last : (places k).card+spent k N=k := old_deficit (le_max_right _ _)
  refine ⟨p,?_,by omega⟩
  change p ≤ (events k (2^g) 2 R N).card
  omega

end Stripes.Mass
