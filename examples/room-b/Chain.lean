import Bound

/- Sharp finite support cost when the all-quiet row need not survive.
   The number of stages is given to this construction. It is a converse
   for the resource bound, not a source of the deadline. -/
noncomputable section
namespace Chain
open Pattern Flow Settlement Earned Memory Bound
variable {d N H B : ℕ}

def countdown (d : ℕ) : Machine (Fin d) where
  start i := i.val=0
  hold i j := j.val=i.val+1
  fire _ := True

theorem reachable (i : ℕ) (x : Fin d) : reach (countdown d) i x ↔ x.val=i := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    constructor
    · rintro ⟨y,p,h⟩
      exact h.trans (congrArg Nat.succ ((ih y).mp p))
    intro h
    have small : i<d := by omega
    exact ⟨⟨i,small⟩,(ih _).mpr rfl,h⟩

theorem possible (i : ℕ) : may (countdown d) i ↔ i<d := by
  constructor
  · rintro ⟨x,h,_⟩
    exact ((reachable i x).mp h) ▸ x.isLt
  intro h
  exact ⟨⟨i,h⟩,(reachable i _).mpr rfl,trivial⟩

theorem realizes (l : N<H) : follows (countdown (H-N)) (stop H) N := by
  constructor
  · intro i
    constructor
    · rintro ⟨x,h⟩
      have eq := (reachable i x).mp h
      rw [stop,ite_eq_left (by omega : N+i<H)]
      exact Flow.pos _
    intro h
    have short : i<H-N := by
      by_contra! big
      simp [stop,show ¬N+i<H by omega,show 0≠H by omega] at h
    exact ⟨⟨i,short⟩,(reachable i _).mpr rfl⟩
  intro i
  rw [possible]
  rcases lt_trichotomy (N+i+1) H with p|p|p
  · rw [stop,ite_eq_left p]
    exact iff_of_true (by omega) (Flow.pos _)
  · rw [p,stop,ite_eq_right (lt_irrefl H),ite_eq_left rfl]
    exact iff_of_true (by omega) (inv_pos.mpr (Flow.size_pos _))
  rw [stop,ite_eq_right p.not_gt,ite_eq_right p.ne']
  exact iff_of_false (by omega) (lt_irrefl _)

theorem range_iff : feasible N H B ↔ N<H ∧ H≤N+B := by
  refine ⟨fun h => ⟨h.1,limit h⟩,?_⟩
  rintro ⟨lt,cap⟩
  refine ⟨lt,Fin (H-N),inferInstance,countdown (H-N),stop H,
    by rw [Fintype.card_fin];omega,legal H,?_,(realizes lt).2⟩
  refine ⟨by omega,?_,?_⟩
  · simpa [stop] using inv_pos.mpr (Flow.size_pos H)
  intro n le
  simp [stop,show ¬n+1<H by omega,show n+1≠H by omega]

end Chain
