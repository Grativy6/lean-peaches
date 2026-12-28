import Panels

namespace Fault
def apart (g : Panel) (x y : Nat) : List Nat → Nat
  | [] => 0
  | i::qs => diff (g i x) (g i y) + apart g x y qs
def Static (g : Panel) (f : Label) (D : Nat → Prop) (d n : Nat) : Prop :=
  ∃ qs : List Nat, qs.length ≤ n ∧ ∀ x y, D x → D y → f x ≠ f y → d ≤ apart g x y qs

theorem smallCharge (row : Bool) (is : List Nat) :
    apart lamp 5 7 is + apart lamp 9 13 is + apart lamp 5 13 is +
      (if row then apart lamp 7 23 is else apart lamp 11 90 is) ≤ is.length := by
  induction is with
  | nil => cases row <;> decide
  | cons i is ih =>
    have unit : diff (lamp i 5) (lamp i 7) + diff (lamp i 9) (lamp i 13) +
       diff (lamp i 5) (lamp i 13) +
       (if row then diff (lamp i 7) (lamp i 23) else diff (lamp i 11) (lamp i 90)) ≤ 1 := by
      cases row <;> rcases i with _|_|_|_|_|_|_|i <;> first | decide | simp [lamp,diff]
    cases row <;> simp [apart] at * <;> omega

theorem smallRepeat (d : Nat) :
    ∃ qs : List Nat, qs.length = 4*d ∧ ∀ x y,ten x → ten y → x ≠ y → d ≤ apart lamp x y qs := by
  induction d with
  | zero => exact ⟨[], rfl, by intros; omega⟩
  | succ d ih =>
    obtain ⟨qs,len,ih⟩ := ih
    refine ⟨1::2::3::4::qs, by simp only [List.length_cons]; omega, ?_⟩
    intro x y l r ne
    specialize ih x y l r ne
    have clash : ¬(lamp 1 x=lamp 1 y ∧ lamp 2 x=lamp 2 y ∧ lamp 3 x=lamp 3 y ∧ lamp 4 x=lamp 4 y) :=
      fun h => ne (distinct l r h.1 h.2.1 h.2.2.1 h.2.2.2)
    simp only [apart,diff]
    repeat' split
    all_goals first | omega | exact False.elim (clash (by repeat first | assumption | constructor))

theorem fixed (r : Bool) (d n : Nat) :
    Static lamp (target r) ten d n ↔ 4*d ≤ n := by
  constructor
  · rintro ⟨is,b,u⟩
    have h := smallCharge r is
    have x := u 5 7 (by decide) (by decide) (by cases r <;> decide)
    have y := u 9 13 (by decide) (by decide) (by cases r <;> decide)
    have z := u 5 13 (by decide) (by decide) (by cases r <;> decide)
    cases r
    · have a := u 11 90 (by decide) (by decide) (by decide)
      simp at h
      omega
    · have a := u 7 23 (by decide) (by decide) (by decide)
      simp at h
      omega
  · intro h
    obtain ⟨qs,len,u⟩ := smallRepeat d
    exact ⟨qs, by omega,fun x y l k v => u _ _ l k (fun e => v (congrArg _ e))⟩

theorem blockCharge (is : List Nat) :
    apart block 0 1 is + apart block 2 3 is ≤ is.length := by
  induction is with
  | nil => decide
  | cons i is ih =>
    have unit : diff (block i 0) (block i 1) + diff (block i 2) (block i 3) ≤ 1 := by
      rcases i with _|_|_|i <;> first | decide | simp [block,diff]
    simp only [apart,List.length_cons]
    omega

theorem blockRepeat (d : Nat) :
    ∃ qs : List Nat, qs.length = 2*d ∧ ∀ x y,four x → four y → full x ≠ full y → d ≤ apart block x y qs := by
  induction d with
  | zero => exact ⟨[], rfl, by intros; omega⟩
  | succ d ih =>
    obtain ⟨qs,len,ih⟩ := ih
    refine ⟨0::2::qs, by simp only [List.length_cons]; omega, ?_⟩
    intro x y l r ne
    specialize ih x y l r ne
    have clash : ¬(block 0 x=block 0 y ∧ block 2 x=block 2 y) := by
      rintro ⟨a,b⟩
      rcases l with rfl|rfl|rfl|rfl <;> rcases r with rfl|rfl|rfl|rfl <;> contradiction
    simp only [apart,diff]
    repeat' split
    all_goals first | omega | exact False.elim (clash (by repeat first | assumption | constructor))

theorem fixedFour (d n : Nat) : Static block full four d n ↔ 2*d ≤ n := by
  constructor
  · rintro ⟨is,b,u⟩
    have h := blockCharge is
    have x := u 0 1 (by decide) (by decide) (by decide)
    have y := u 2 3 (by decide) (by decide) (by decide)
    omega
  · intro h
    obtain ⟨qs,len,u⟩ := blockRepeat d
    exact ⟨qs, by omega,u⟩
end Fault
