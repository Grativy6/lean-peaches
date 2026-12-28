import Shape
namespace Shape
open Peaches Peaches.Live

variable {n a b k : Nat} {s : Log n} {g : Gate} {e : Bool}

/-- Once the exact matched control gives e, only work questions remain. -/
def After (g : Gate) (e : Bool) (a b : Nat) (s : Log n) : Nat → Prop
  | 0 => fixed g e a b s
  | d+1 => fixed g e a b s ∨
    ∃ i, After g e a b (pass s i) d ∧ After g e a b (miss s i) d

/-- Work first, control first, or stop if all surviving pairs agree.
The empty set of worlds costs nothing on unreachable branches. -/
def Before (g : Gate) (a b : Nat) (s : Log n) : Nat → Prop
  | 0 => done g a b s
  | d+1 => done g a b s ∨ (∀ z, After g z a b s d) ∨
    ∃ i, Before g a b (pass s i) d ∧ Before g a b (miss s i) d

theorem restrict : After g e a b s k ↔ (col g e → Can a b s k) := by
  induction k generalizing s with
  | zero =>
    rw [After,fixed_iff,Can]
    exact ⟨fun h z l => h ⟨l,z⟩,fun h ⟨l,z⟩ => h z l⟩
  | succ k ih =>
    rw [After, fixed_iff,Can]
    constructor
    · rintro (endNow|⟨i,p,m⟩) z
      · exact Or.inl fun h => endNow ⟨h,z⟩
      · exact Or.inr ⟨i,ih.mp p z,ih.mp m z⟩
    · intro strat
      by_cases h : col g e
      · rcases strat h with endNow|⟨i,p,m⟩
        · exact Or.inl fun f => endNow f.1
        · exact Or.inr ⟨i,ih.mpr (fun _ => p),ih.mpr (fun _ => m)⟩
      · exact Or.inl fun f => h f.2

theorem diagonal (w : wide g) (l : Both a b s) (diag : ¬fork g) :
    Before g a b s k ↔ 1 ≤ k := by
  cases k with
  | zero => exact iff_of_false (live_open w l) (by decide)
  | succ d =>
    exact iff_of_true (Or.inr (Or.inl fun e => restrict.mpr fun c =>
      (diag ⟨e,c⟩).elim)) (Nat.succ_le_succ (Nat.zero_le _))

theorem add_control (w : wide g) (f : fork g) :
    Before g a b s (k+1) ↔ Can a b s k := by
  refine ⟨?_, fun strat => Or.inr (Or.inl fun _ => restrict.mpr fun _ => strat)⟩
  obtain ⟨x,hx⟩ := other g w f
  obtain ⟨e,he⟩ := f
  induction k generalizing s with
  | zero =>
    rintro (z | ctrl | ⟨i,p,m⟩)
    · exact fun l => live_open w l z
    · exact restrict.mp (ctrl e) he
    · intro l
      rcases keep (either_value l x) i with y|y
      · exact survives y hx p
      · exact survives y hx m
  | succ k ih =>
    rintro (z | ctrl | ⟨i,p,m⟩)
    · exact stop (fun l => live_open w l z) _
    · exact restrict.mp (ctrl e) he
    · exact Or.inr ⟨i,ih p,ih m⟩

theorem price (w : wide g) (l : Both a b s) (f : fork g) :
    Before g a b s k ↔ remaining a b s + 1 ≤ k := by
  cases k with
  | zero => exact iff_of_false (live_open w l) (by omega)
  | succ k => rw [add_control w f,cost_iff,imp_iff_right l,Nat.succ_le_succ_iff]
end Shape
