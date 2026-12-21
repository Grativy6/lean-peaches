import Realize

/- A stop cannot be postponed arbitrarily by any controller with a
   bounded set of hidden states and time-independent behavior along
   the all-holds path. No permanent quiet probability is needed. -/
noncomputable section
namespace Bound
open Pattern GapWord Flow Earned Memory
variable {S : Type} {w : Rates} {N d : ℕ}

/-- Follow only the change support. No requirement on the state path
    after the final release or on a quiet survivor at that time. -/
def matchesHits (m : Machine S) (w : Rates) (N : ℕ) :=
  ∀ i, may m i ↔ 0 < w (N+i+1) (N+i+1)

theorem any_end [Fintype S] (m : Machine S) (p : matchesHits m w N)
    (cut : stops w (N+d)) (later : 0<d) : d ≤ Fintype.card S := by
  have last : may m (d-1) := (p _).mpr (by
    rw [show N+(d-1)+1=N+d by omega]
    exact cut.2.1)
  have pick (i : Fin d) : ∃ x, reach m i x ∧ wait m (d-1-i) x := by
    apply (Memory.join _ _ _).mp
    rwa [show i.val+(d-1-i.val)=d-1 by omega]
  obtain ⟨f,spec⟩ := Classical.axiomOfChoice pick
  have sep (i j : Fin d) (lt : i<j) : f i ≠ f j := by
    intro e
    have more : may m (j+(d-1-i)) :=
      (Memory.join m _ _).mpr ⟨f j,(spec j).1,e ▸ (spec i).2⟩
    exact ((p _).mp more).ne' (cut.2.2 _ (by omega))
  have inj : Function.Injective f := by
    intro i j e
    rcases lt_trichotomy i j with l|l|l
    · exact (sep _ _ l e).elim
    · exact l
    exact (sep _ _ l e.symm).elim
  simpa using Fintype.card_le_of_injective f inj

theorem later_quiet (h : Law w) (cut : stops w (N+d)) (later : 0<d) :
    0 < w N 0 :=
  Maximin.open_before h cut.2.1 (show N<N+d by omega) 0 (Nat.zero_le _)

theorem box [Fintype S] {m : Device.Box S} (h : Law w) (r : Device.realizes m w N)
    (cut : stops w (N+d)) (later : 0<d) : d ≤ Fintype.card S := by
  have g := Device.follows_quiet h r (later_quiet h cut later)
  exact any_end _ g.2 cut later

/-- Allow the controller and initialization to vary from one
    experiment to another. Charge only the number of states. -/
def feasible (N H B : ℕ) :=
  N<H ∧ ∃ (S : Type) (fs : Fintype S), ∃ (m : Machine S) (w : Rates),
    @Fintype.card S fs ≤ B ∧ Law w ∧ stops w H ∧ matchesHits m w N

theorem limit {H B : ℕ} (f : feasible N H B) : H ≤ N+B := by
  obtain ⟨l,S,fs,m,w,small,_,s,p⟩ := f
  have g := any_end m p (d:=H-N) (by rwa [Nat.add_sub_of_le l.le]) (by omega)
  omega

end Bound
