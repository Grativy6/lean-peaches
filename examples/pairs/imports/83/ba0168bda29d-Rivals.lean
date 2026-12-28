import LedgerBridge
namespace Rivals
open Window.PrimeBand EarnedShelf.Learning

def nine (n : Nat) := digit n=9
def dropped (n : Nat) := record 2 n ∧ nine n ∧ ¬record 3 n
def name (t : Nat) := 43+289*t
def foreign (x : Nat) := ∃ n,record 2 n ∧ n≠x ∧ digit n=digit x

theorem dropped_iff (n : Nat) : dropped n ↔
    ∃ t, (1≤t ∧ t<17) ∧ n%4913=name t := by
  unfold dropped nine digit name
  rw [stage2,stage3]
  constructor
  · intro H
    exact ⟨n%4913/289,by omega,by omega⟩
  · rintro ⟨t,T,E⟩
    omega

theorem retry (t c : Nat) (T : 1≤t ∧ t<17) : dropped (name t+4913*c) := by
  apply (dropped_iff _).mpr
  refine ⟨t,T,?_⟩
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt]
  unfold name;omega

theorem past {d : Nat} (L : 4≤d) (H : Nat → Prop) : ¬Knows (record d) H := by
  intro K
  obtain ⟨x,X⟩ := K.1
  have B : ∀ a,4≤a → ¬record a x := by
    intro a Y
    induction a,Y using Nat.le_induction with
    | base => exact fun E => nodoor ⟨x,E⟩
    | succ a _ ih => exact fun E => ih (step_record a _ E)
  exact B d L X

theorem force (d : Nat) : Knows (record d) nine ↔ d=3 := by
  constructor
  · intro K
    by_cases L : 4≤d
    · exact (past L _ K).elim
    have W : record 2 52 := (stage2 _).mpr (by decide)
    have D : ¬nine 52 := by unfold nine digit; decide
    interval_cases d
    · exact (D (K.2 52 (step_record 0 _ (step_record 1 _ W)))).elim
    · exact (D (K.2 52 (step_record 1 _ W))).elim
    · exact (D (K.2 52 W)).elim
    · rfl
  · rintro rfl;exact resolved_at_three.2

theorem twin (x : Nat) (H : record 2 x) : foreign x := by
  rw [stage2] at H
  refine ⟨x+289,(stage2 _).mpr (by omega),by omega,?_⟩
  unfold digit;omega

def child (n : Nat) := n/289%17
def possible (n : Nat) := ∃ y,record 3 y ∧ y%289=n%289
def tests (f : Nat → Nat) :=
  ∃ g : Nat → Bool, ∀ n,record 2 n → (g (f n)=true ↔ record 3 n)

theorem test_any (n : Nat) (R : record 2 n) : possible n ↔ nine n := by
  rw [stage2] at R
  unfold possible nine digit
  constructor
  · rintro ⟨y,Y,E⟩
    rw [stage3] at Y
    omega
  · intro N
    exact ⟨43,(stage3 _).mpr (by decide),by omega⟩

theorem test_exact (n : Nat) (R : record 2 n) : record 3 n ↔ nine n ∧ child n=0 := by
  rw [stage2] at R
  rw [stage3]
  unfold nine digit child
  omega

theorem not_old : ¬tests (fun n => n%289) := by
  rintro ⟨g,G⟩
  have V := (G 43 ((stage2 _).mpr (by decide))).mpr ((stage3 _).mpr (by decide))
  have U := (G 332 ((stage2 _).mpr (by decide))).mp V
  exact (by decide : ¬332%4913=43) ((stage3 _).mp U)

theorem not_new : ¬tests child := by
  rintro ⟨g,G⟩
  have V := (G 43 ((stage2 _).mpr (by decide))).mpr ((stage3 _).mpr (by decide))
  have U := (G 52 ((stage2 _).mpr (by decide))).mp V
  exact (by decide : ¬52%4913=43) ((stage3 _).mp U)

end Rivals
