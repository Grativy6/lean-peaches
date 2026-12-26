import Exceptions
open RunNames Retired Keep Roof Fingerprint Partner Dispatch Calendar Exceptions

def input0 (k : Nat) : Nat := [1, 0, 1, 1][k]?.getD 0
def script0 (k a : Nat) : Bool := ([[true, false, false], [true, true, true], [false, true, false], [false, false, true]][k]?.getD [])[a]?.getD false
def menu0 : Scope := fun j r => ∃ k, k<4 ∧ j=input0 k ∧ r=script0 k
theorem fail_0_all : ¬ Alternative 5 3 allOn menu0 (input0 0) (script0 0) := by
  rintro ⟨j,hj,d,r,⟨u,hk,jx,rx⟩,c⟩
  subst j;subst r
  cases u
  case zero => exact d rfl
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 5 (input0 0) (input0 1) (script0 0 0) (script0 1 0) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 0 ⟨by unfold ltN; decide,rfl⟩)
    exact (show (input0 1) ≠ 2 by decide) eq.1
  rename_i u
  cases u
  case zero => exact d rfl
  rename_i u
  cases u
  case zero => exact d rfl
  rename_i u
  omega
theorem pass_0_0 : Alternative 5 3 (Skip 0) menu0 (input0 0) (script0 0) := by
  have hn : 3 ≤ 5 := by decide
  have hi : input0 0 < 5 := by decide
  have hj : input0 1 < 5 := by decide
  have d : input0 0 ≠ input0 1 := by decide
  refine ⟨_,hj,d,script0 1,⟨1,by decide,rfl,rfl⟩,?_⟩
  apply (trace_law 5 3 (Skip 0) 1 (input0 0) (script0 0) (input0 1) (script0 1) hn ⟨by unfold ltN;decide,rfl⟩ hi hj d).mpr
  exact ⟨rfl,(vote_law _ _ _ _).mp rfl,(vote_law _ _ _ _).mp rfl⟩
theorem fail_0_1 : ¬ Alternative 5 3 (Skip 1) menu0 (input0 0) (script0 0) := by
  rintro ⟨j,hj,d,r,⟨u,hk,jx,rx⟩,c⟩
  subst j;subst r
  cases u
  case zero => exact d rfl
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 5 (input0 0) (input0 1) (script0 0 0) (script0 1 0) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 0 ⟨by unfold ltN; decide,rfl⟩)
    exact (show (input0 1) ≠ 2 by decide) eq.1
  rename_i u
  cases u
  case zero => exact d rfl
  rename_i u
  cases u
  case zero => exact d rfl
  rename_i u
  omega
theorem fail_0_2 : ¬ Alternative 5 3 (Skip 2) menu0 (input0 0) (script0 0) := by
  rintro ⟨j,hj,d,r,⟨u,hk,jx,rx⟩,c⟩
  subst j;subst r
  cases u
  case zero => exact d rfl
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 5 (input0 0) (input0 1) (script0 0 0) (script0 1 0) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 0 ⟨by unfold ltN; decide,rfl⟩)
    exact (show (input0 1) ≠ 2 by decide) eq.1
  rename_i u
  cases u
  case zero => exact d rfl
  rename_i u
  cases u
  case zero => exact d rfl
  rename_i u
  omega
theorem claim_0 : both (deny (Alternative 5 3 allOn menu0 (input0 0) (script0 0))) (deny (Alternative 5 3 (Skip 1) menu0 (input0 0) (script0 0))) := by
  exact ⟨fail_0_all,fail_0_1⟩
