import Stationary

/- A support-level memory bound. At a fixed quiet clock reading the
   hidden controller need not be deterministic. Its possible holds and
   changes are state based. Any positive-probability finite-state Markov
   implementation along this path must pass this reachability test. -/
noncomputable section
namespace Memory
open Pattern Flow Moving GapWord Earned
variable {S : Type} {w : Rates} {N d : ℕ}

structure Machine (S : Type) where
  start : S → Prop
  hold : S → S → Prop
  fire : S → Prop

def reach (m : Machine S) : ℕ → S → Prop
  | 0 => m.start
  | i+1 => fun y => ∃ x, reach m i x ∧ m.hold x y

def wait (m : Machine S) : ℕ → S → Prop
  | 0 => m.fire
  | i+1 => fun x => ∃ y, m.hold x y ∧ wait m i y

def may (m : Machine S) (i : ℕ) := ∃ x, reach m i x ∧ m.fire x

theorem join (m : Machine S) (i j : ℕ) :
    may m (i+j) ↔ ∃ x, reach m i x ∧ wait m j x := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    rw [show i+(j+1)=i+1+j by omega,ih]
    constructor
    · rintro ⟨y,⟨x,a,b⟩,c⟩
      exact ⟨x,a,y,b,c⟩
    rintro ⟨x,a,y,b,c⟩
    exact ⟨y,⟨x,a,b⟩,c⟩

/-- It can fire at gap d after reset, never later. There is also
    a path that holds for all d gaps. Path length zero is the reset. -/
def sharpEnd (m : Machine S) (d : ℕ) :=
  0 < d ∧ may m (d-1) ∧ (∀ k, d≤k → ¬may m k) ∧ ∃ x, reach m d x

theorem distinct_states (m : Machine S) (endAt : sharpEnd m d) :
    ∃ f : Fin (d+1) → S, Function.Injective f := by
  have pick (i : Fin (d+1)) : ∃ x, reach m i x ∧ (i.val<d → wait m (d-1-i) x) := by
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ i.isLt) with eq|lt
    · obtain ⟨x,h⟩ := endAt.2.2.2
      exact ⟨x,by rwa [eq],fun bad => by omega⟩
    have h : may m (i+(d-1-i)) := by
      rw [show i.val+(d-1-i.val)=d-1 by omega]
      exact endAt.2.1
    obtain ⟨x,p,q⟩ := (join m _ _).mp h
    exact ⟨x,p,fun _ => q⟩
  obtain ⟨f,spec⟩ := Classical.axiomOfChoice pick
  have separate (i j : Fin (d+1)) (lt : i<j) : f i ≠ f j := by
    intro e
    have more : may m (j+(d-1-i)) :=
      (join m _ _).mpr ⟨f j,(spec j).1,e ▸ (spec i).2 (by omega)⟩
    exact (endAt.2.2.1 _ (by omega)) more
  refine ⟨f,fun i j e => ?_⟩
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (separate i j lt e).elim
  · exact eq
  exact (separate j i gt e.symm).elim

theorem price [Fintype S] (m : Machine S) (endAt : sharpEnd m d) :
    d+1 ≤ Fintype.card S := by
  obtain ⟨f,inj⟩ := distinct_states m endAt
  simpa using Fintype.card_le_of_injective f inj

/-- Only quiet prefixes are inspected. No assumptions are made about
    the machine's visible states after the first change. -/
def follows (m : Machine S) (w : Rates) (N : ℕ) :=
  (∀ i, (∃ x, reach m i x) ↔ 0 < w (N+i) 0) ∧
  (∀ i, may m i ↔ 0 < w (N+i+1) (N+i+1))

theorem charged (m : Machine S) (p : follows m w N) (last : stops w (N+d))
    (later : 0<d) (quiet : 0<w (N+d) 0) : sharpEnd m d := by
  refine ⟨later,(p.2 _).mpr ?_,fun k h => ?_,(p.1 d).mpr quiet⟩
  · rw [show N+(d-1)+1=N+d by omega]
    exact last.2.1
  intro next
  exact ((p.2 k).mp next).ne' (last.2.2 _ (by omega))

theorem required [Fintype S] (m : Machine S) {D b : ℕ}
    (p : follows m w N) (a : optimal w b N D) :
    b+4 ≤ Fintype.card S := by
  have l : stops w (N+(b+3)) := by rw [← add_assoc];exact final_change a
  have quiet : 0 < w (N+(b+3)) 0 := by
    rw [← add_assoc]
    exact (ends a).2.2.1
  exact price m (charged m p l (by omega) quiet)

end Memory
