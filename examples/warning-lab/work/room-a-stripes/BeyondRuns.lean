import OrdinaryMass

noncomputable section
namespace Stripes.RunMass
open Run Phase Frequency Finset Filter Topology
open Window.Settling (cleared)
open Window.Roots (places)
open scoped Classical

variable {k d a N : ℕ}

def included (a : ℕ) : Prop := ∃ n p, Shape a n p

def here (k a d : ℕ) := if included a then loss (cleared k) a d else 0
def elsewhere (k a d : ℕ) := if included a then 0 else loss (cleared k) a d
def fromFamily (k N : ℕ) := ∑ d ∈ range N, ∑ a ∈ range (2^d), here k a d
def remainder (k N : ℕ) := ∑ d ∈ range N, ∑ a ∈ range (2^d), elsewhere k a d

theorem decomposition (k N : ℕ) :
    fromFamily k N+remainder k N=lost (cleared k) 0 0 N := by
  induction N with
  | zero => simp [fromFamily,remainder,lost]
  | succ d ih =>
    have each (a) : here k a d+elsewhere k a d=lost (cleared k) a d 1 := by
      unfold here elsewhere
      split <;> simp [lost]
    rw [cut_level,← ih,fromFamily,fromFamily,remainder,remainder,sum_range_succ,sum_range_succ]
    simp only [← each,sum_add_distrib]
    omega

theorem only_here (low : a < 2^d) (pos : 0 < here k a d) :
    a=Locator.place k ∧ d=Locator.step k ∧ here k a d=2 ∧ direct k := by
  unfold here at *
  split at pos
  · rename_i h
    rw [ite_eq_left h]
    obtain ⟨n,p,g⟩ := h
    obtain ⟨hit,cost⟩ := Locator.necessary g low pos
    have data := Locator.locate g hit
    exact ⟨data.2.2.1.symm,data.2.2.2.symm,cost,a,n,p,d,g,low,pos⟩
  · omega

theorem charged (forward : direct k) : fromFamily k (horizon k)=2 := by
  obtain ⟨a,n,p,d,g,lo,drop⟩ := forward
  obtain ⟨hit,paid⟩ := Locator.necessary g lo drop
  obtain ⟨_,_,whereAt,whenAt⟩ := Locator.locate g hit
  have before := Seeds.before_end hit
  rw [fromFamily,sum_eq_single_of_mem d (mem_range.mpr before)]
  · rw [sum_eq_single_of_mem a (mem_range.mpr lo)]
    · rw [here,ite_eq_left ⟨n,p,g⟩,paid]
    · intro x mem ne
      by_contra! more
      have := (only_here (mem_range.mp mem) (Nat.pos_of_ne_zero more)).1
      exact ne (this.trans whereAt)
  · intro j _ ne
    apply sum_eq_zero
    intro x mem
    by_contra! more
    have := (only_here (mem_range.mp mem) (Nat.pos_of_ne_zero more)).2.1
    exact ne (this.trans whenAt)

theorem exact_charge (k : ℕ) : fromFamily k (horizon k)=if direct k then 2 else 0 := by
  split
  · exact charged (by assumption)
  · rename_i free
    apply sum_eq_zero
    intro j _
    apply sum_eq_zero
    intro a mem
    by_contra! more
    exact free (only_here (mem_range.mp mem) (Nat.pos_of_ne_zero more)).2.2.2

theorem all_costs (k : ℕ) :
    (places k).card+(if direct k then 2 else 0)+remainder k (horizon k)=k := by
  rw [← exact_charge,add_assoc,decomposition,total_loss]

theorem outside_loss (more : (places k).card+2 < k) :
    ∃ d < horizon k, ∃ a < 2^d, ¬included a ∧ 2 ≤ loss (cleared k) a d := by
  by_contra! none
  have zero : remainder k (horizon k)=0 := by
    apply sum_eq_zero
    intro j mem
    apply sum_eq_zero
    intro a small
    unfold elsewhere
    split
    · rfl
    · rename_i out
      have lt := none j (mem_range.mp mem) a (mem_range.mp small) out
      have step := loss_zero_or_two_le (cleared k) a j
      dsimp only at step
      unfold loss at *
      omega
  have h := all_costs k
  split at h <;> omega

/-- Fix any ending. The contribution from all addresses outside
    this family is still unbounded on whole longer endings. -/
theorem outside_unbounded (h r b : ℕ) (small : b < 2^r) :
    ∃ e x, r ≤ e ∧ x < 2^e ∧ ∀ k : ℕ, k%2^e=x →
      k%2^r=b ∧ 2*h ≤ remainder k (horizon k) := by
  obtain ⟨e,x,grow,lo,keep⟩ := unbounded_in_class (h+1) r b small
  refine ⟨e,x,grow,lo,fun k rem => ?_⟩
  obtain ⟨same,large⟩ := keep k rem
  have eq := all_costs k
  split at eq <;> exact ⟨same,by omega⟩

theorem limiting_fraction :
    Tendsto (fun X : ℕ => ((census X).card:ℝ)/X) atTop (𝓝 mass) ∧
    Irrational mass ∧ firstFraction < mass ∧ mass ≤ firstFraction+1/2^256 :=
  ⟨density,irrational_mass,enclosure⟩

end Stripes.RunMass
