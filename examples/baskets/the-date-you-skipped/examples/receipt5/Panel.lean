import Exceptions
open RunNames Retired Keep Roof Fingerprint Partner Dispatch Calendar Exceptions

def input0 (k : Nat) : Nat := [0, 1, 1, 1, 1, 1][k]?.getD 0
def script0 (k a : Nat) : Bool := ([[true, true, true, true, true], [true, false, false, false, false], [false, true, false, false, false], [false, false, true, false, false], [false, false, false, true, false], [false, false, false, false, true]][k]?.getD [])[a]?.getD false
def menu0 : Scope := fun j r => ∃ k, k<6 ∧ j=input0 k ∧ r=script0 k
theorem fail_0_all : ¬ Alternative 5 5 allOn menu0 (input0 0) (script0 0) := by
  rintro ⟨j,hj,d,r,⟨u,hk,jx,rx⟩,c⟩
  subst j;subst r
  cases u
  case zero => exact d rfl
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 5 (input0 0) (input0 1) (script0 0 0) (script0 1 0) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 0 ⟨by unfold ltN; decide,rfl⟩)
    exact (show script0 1 0 ≠ false by decide) eq.2
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 5 (input0 0) (input0 2) (script0 0 1) (script0 2 1) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 1 ⟨by unfold ltN; decide,rfl⟩)
    exact (show script0 2 1 ≠ false by decide) eq.2
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 5 (input0 0) (input0 3) (script0 0 2) (script0 3 2) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 2 ⟨by unfold ltN; decide,rfl⟩)
    exact (show script0 3 2 ≠ false by decide) eq.2
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 5 (input0 0) (input0 4) (script0 0 3) (script0 4 3) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 3 ⟨by unfold ltN; decide,rfl⟩)
    exact (show script0 4 3 ≠ false by decide) eq.2
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 5 (input0 0) (input0 5) (script0 0 4) (script0 5 4) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 4 ⟨by unfold ltN; decide,rfl⟩)
    exact (show script0 5 4 ≠ false by decide) eq.2
  rename_i u
  omega
theorem pass_0_0 : Alternative 5 5 (Skip 0) menu0 (input0 0) (script0 0) := by
  have hn : 3 ≤ 5 := by decide
  have hi : input0 0 < 5 := by decide
  have hj : input0 1 < 5 := by decide
  have d : input0 0 ≠ input0 1 := by decide
  refine ⟨_,hj,d,script0 1,⟨1,by decide,rfl,rfl⟩,?_⟩
  apply (trace_law 5 5 (Skip 0) 1 (input0 0) (script0 0) (input0 1) (script0 1) hn ⟨by unfold ltN;decide,rfl⟩ hi hj d).mpr
  exact ⟨rfl,(vote_law _ _ _ _).mp rfl,(vote_law _ _ _ _).mp rfl⟩
theorem pass_0_1 : Alternative 5 5 (Skip 1) menu0 (input0 0) (script0 0) := by
  have hn : 3 ≤ 5 := by decide
  have hi : input0 0 < 5 := by decide
  have hj : input0 2 < 5 := by decide
  have d : input0 0 ≠ input0 2 := by decide
  refine ⟨_,hj,d,script0 2,⟨2,by decide,rfl,rfl⟩,?_⟩
  apply (trace_law 5 5 (Skip 1) 0 (input0 0) (script0 0) (input0 2) (script0 2) hn ⟨by unfold ltN;decide,rfl⟩ hi hj d).mpr
  exact ⟨rfl,(vote_law _ _ _ _).mp rfl,(vote_law _ _ _ _).mp rfl⟩
theorem pass_0_2 : Alternative 5 5 (Skip 2) menu0 (input0 0) (script0 0) := by
  have hn : 3 ≤ 5 := by decide
  have hi : input0 0 < 5 := by decide
  have hj : input0 3 < 5 := by decide
  have d : input0 0 ≠ input0 3 := by decide
  refine ⟨_,hj,d,script0 3,⟨3,by decide,rfl,rfl⟩,?_⟩
  apply (trace_law 5 5 (Skip 2) 0 (input0 0) (script0 0) (input0 3) (script0 3) hn ⟨by unfold ltN;decide,rfl⟩ hi hj d).mpr
  exact ⟨rfl,(vote_law _ _ _ _).mp rfl,(vote_law _ _ _ _).mp rfl⟩
theorem pass_0_3 : Alternative 5 5 (Skip 3) menu0 (input0 0) (script0 0) := by
  have hn : 3 ≤ 5 := by decide
  have hi : input0 0 < 5 := by decide
  have hj : input0 4 < 5 := by decide
  have d : input0 0 ≠ input0 4 := by decide
  refine ⟨_,hj,d,script0 4,⟨4,by decide,rfl,rfl⟩,?_⟩
  apply (trace_law 5 5 (Skip 3) 0 (input0 0) (script0 0) (input0 4) (script0 4) hn ⟨by unfold ltN;decide,rfl⟩ hi hj d).mpr
  exact ⟨rfl,(vote_law _ _ _ _).mp rfl,(vote_law _ _ _ _).mp rfl⟩
theorem pass_0_4 : Alternative 5 5 (Skip 4) menu0 (input0 0) (script0 0) := by
  have hn : 3 ≤ 5 := by decide
  have hi : input0 0 < 5 := by decide
  have hj : input0 5 < 5 := by decide
  have d : input0 0 ≠ input0 5 := by decide
  refine ⟨_,hj,d,script0 5,⟨5,by decide,rfl,rfl⟩,?_⟩
  apply (trace_law 5 5 (Skip 4) 0 (input0 0) (script0 0) (input0 5) (script0 5) hn ⟨by unfold ltN;decide,rfl⟩ hi hj d).mpr
  exact ⟨rfl,(vote_law _ _ _ _).mp rfl,(vote_law _ _ _ _).mp rfl⟩
theorem claim_0 : Trap 5 5 menu0 (input0 0) (script0 0) := by
  refine ⟨?_,fail_0_all⟩
  intro u hu; change u<5 at hu
  cases u
  case zero => exact pass_0_0
  rename_i u
  cases u
  case zero => exact pass_0_1
  rename_i u
  cases u
  case zero => exact pass_0_2
  rename_i u
  cases u
  case zero => exact pass_0_3
  rename_i u
  cases u
  case zero => exact pass_0_4
  rename_i u
  omega
