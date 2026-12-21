/- The nineteenth gap. 19 December 2026, Chris Pang's workshop.
   Standalone Lean 4. No Mathlib or other packages required.

   H counts gaps. T counts turns, including the starting turn.
   Before a final change, f counts changes and r dates the last one.
   Compare f/r to (f+1)/H via products. Require a previous change
   and at least one hold. For T ≥ 2, room
   for every old count is exactly T < H. The comparison theorem
   in the larger workshop verifies that translation.

   This file proves which deadline qualifies. The population,
   firing rule and physical interpretation are separate questions. -/
namespace Nineteen

def visible (H : Nat) : Prop :=
  ∀ r f : Fin H, 0 < f.val → f.val ≤ r.val → f.val + 1 < H →
    f.val * H ≠ (f.val + 1) * r.val

instance (H : Nat) : Decidable (visible H) := by unfold visible; infer_instance

def first (T H : Nat) :=
  T < H ∧ visible H ∧ ∀ J, T < J → visible J → H ≤ J

theorem eighteen : ¬visible 18 :=
  fun g => g ⟨9, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide) (by decide) rfl

set_option maxHeartbeats 1500000 in
theorem nineteen : visible 19 := by decide

theorem after_seventeen : first 17 19 := by
  refine ⟨by decide, nineteen, ?_⟩
  intro J later ok
  rcases Nat.eq_or_lt_of_le (show 18 ≤ J from later) with e | farther
  · exact (eighteen (e.symm ▸ ok)).elim
  exact farther

/- Three small helpers keep the whole argument within the kernel's
   rules for natural numbers, including existential witnesses. -/
theorem span {r H : Nat} (l : r ≤ H) : ∃ d : Nat, H = r + d := by
  induction l with
  | refl => exact ⟨0,rfl⟩
  | step _ ih =>
    obtain ⟨d,h⟩ := ih
    exact ⟨d+1,congrArg Nat.succ h⟩

theorem cancel (a : Nat) {b c : Nat} (eq : a+b=a+c) : b=c := by
  rw [Nat.add_comm a b,Nat.add_comm a c] at eq
  induction a with
  | zero => exact eq
  | succ a ih => exact ih (Nat.succ.inj eq)

theorem locate {n : Nat} (P : Fin n → Prop) [∀ i, Decidable (P i)]
    (fail : ¬∀ i, P i) : ∃ i, ¬P i := by
  induction n with
  | zero => exact (fail (fun i => Fin.elim0 i)).elim
  | succ n ih =>
    by_cases start : P ⟨0,Nat.succ_pos n⟩
    · have later : ¬∀ i : Fin n, P i.succ := by
        intro ok
        apply fail
        rintro ⟨i,bound⟩
        cases i with
        | zero => exact start
        | succ j => exact ok ⟨j,Nat.le_of_succ_le_succ bound⟩
      obtain ⟨i,g⟩ := ih (fun j => P j.succ) later
      exact ⟨i.succ,g⟩
    exact ⟨⟨0,Nat.succ_pos n⟩,start⟩

/-- The arithmetic consequence. No factorization is fed to the reader. -/
theorem repeat_iff (H : Nat) :
    ¬visible H ↔ ∃ m d : Nat, 2 ≤ m ∧ 2 ≤ d ∧ H = m * d := by
  constructor
  · intro fail
    unfold visible at fail
    obtain ⟨r,bad⟩ := locate _ fail
    obtain ⟨f,stuck⟩ := locate _ bad
    obtain ⟨pos,u⟩ := Decidable.not_imp_iff_and_not.mp stuck
    obtain ⟨_,v⟩ := Decidable.not_imp_iff_and_not.mp u
    obtain ⟨room,w⟩ := Decidable.not_imp_iff_and_not.mp v
    have tie := Decidable.of_not_not w
    obtain ⟨d,len⟩ := span (Nat.le_of_lt r.isLt)
    have side : H=(f.val+1)*d := by
      apply cancel ((f.val+1)*r.val)
      rw [← Nat.mul_add,← len,← tie,Nat.succ_mul]
    refine ⟨f.val+1,d,Nat.succ_le_succ pos,?_,side⟩
    cases d with
    | zero =>
      exact (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq room side)).elim
    | succ d =>
      cases d with
      | zero =>
        have e : H=f.val+1 := side.trans (Nat.mul_one _)
        exact (Nat.lt_irrefl _ (Nat.lt_of_lt_of_eq room e)).elim
      | succ d => exact Nat.succ_le_succ (Nat.succ_pos _)
  rintro ⟨m,d,a,b,len⟩ read
  cases m with
  | zero => exact (Nat.not_succ_le_zero _ a).elim
  | succ f =>
    rw [Nat.succ_mul] at len
    have one := Nat.le_trans (by decide : 1 ≤ 2) b
    have le := Nat.le_mul_of_pos_right f one
    have room : f+1<H := Nat.lt_of_lt_of_eq (Nat.add_le_add le b) len.symm
    have fits : f*d<H := Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right one) len.symm
    apply read ⟨f*d,fits⟩ ⟨f,Nat.lt_trans (Nat.lt_succ_self f) room⟩
      (Nat.le_of_succ_le_succ a) le room
    change f*H=(f+1)*(f*d)
    rw [len,Nat.mul_add,Nat.succ_mul]

end Nineteen

#print axioms Nineteen.eighteen
#print axioms Nineteen.nineteen
#print axioms Nineteen.after_seventeen
#print axioms Nineteen.span
#print axioms Nineteen.cancel
#print axioms Nineteen.locate
#print axioms Nineteen.repeat_iff
