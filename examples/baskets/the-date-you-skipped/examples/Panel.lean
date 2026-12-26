import Exceptions
open RunNames Retired Keep Roof Fingerprint Partner Dispatch Calendar Exceptions

def input0 (k : Nat) : Nat := [0, 1, 2][k]?.getD 0
def script0 (k a : Nat) : Bool := ([[true, false], [false, false], [true, true]][k]?.getD [])[a]?.getD false
def menu0 : Scope := fun j r => ∃ k, k<3 ∧ j=input0 k ∧ r=script0 k
theorem fail_0_all : ¬ Alternative 3 2 allOn menu0 (input0 0) (script0 0) := by
  rintro ⟨j,hj,d,r,⟨u,hk,jx,rx⟩,c⟩
  subst j;subst r
  cases u
  case zero => exact d rfl
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 3 (input0 0) (input0 1) (script0 0 1) (script0 1 1) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 1 ⟨by unfold ltN; decide,rfl⟩)
    exact (show (input0 1) ≠ 2 by decide) eq.1
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 3 (input0 0) (input0 2) (script0 0 0) (script0 2 0) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 0 ⟨by unfold ltN; decide,rfl⟩)
    exact (show (input0 2) ≠ 1 by decide) eq.1
  rename_i u
  omega
theorem pass_0_0 : Alternative 3 2 (Skip 0) menu0 (input0 0) (script0 0) := by
  have hn : 3 ≤ 3 := by decide
  have hi : input0 0 < 3 := by decide
  have hj : input0 2 < 3 := by decide
  have d : input0 0 ≠ input0 2 := by decide
  refine ⟨_,hj,d,script0 2,⟨2,by decide,rfl,rfl⟩,?_⟩
  apply (trace_law 3 2 (Skip 0) 1 (input0 0) (script0 0) (input0 2) (script0 2) hn ⟨by unfold ltN;decide,rfl⟩ hi hj d).mpr
  exact ⟨rfl,(vote_law _ _ _ _).mp rfl,(vote_law _ _ _ _).mp rfl⟩
theorem pass_0_1 : Alternative 3 2 (Skip 1) menu0 (input0 0) (script0 0) := by
  have hn : 3 ≤ 3 := by decide
  have hi : input0 0 < 3 := by decide
  have hj : input0 1 < 3 := by decide
  have d : input0 0 ≠ input0 1 := by decide
  refine ⟨_,hj,d,script0 1,⟨1,by decide,rfl,rfl⟩,?_⟩
  apply (trace_law 3 2 (Skip 1) 0 (input0 0) (script0 0) (input0 1) (script0 1) hn ⟨by unfold ltN;decide,rfl⟩ hi hj d).mpr
  exact ⟨rfl,(vote_law _ _ _ _).mp rfl,(vote_law _ _ _ _).mp rfl⟩
theorem claim_0 : Trap 3 2 menu0 (input0 0) (script0 0) := by
  refine ⟨?_,fail_0_all⟩
  intro u hu; change u<2 at hu
  cases u
  case zero => exact pass_0_0
  rename_i u
  cases u
  case zero => exact pass_0_1
  rename_i u
  omega

def input1 (k : Nat) : Nat := [0, 1, 1][k]?.getD 0
def script1 (k a : Nat) : Bool := ([[true, true], [false, false], [false, true]][k]?.getD [])[a]?.getD false
def menu1 : Scope := fun j r => ∃ k, k<3 ∧ j=input1 k ∧ r=script1 k
theorem pass_1_all : Alternative 3 2 allOn menu1 (input1 0) (script1 0) := by
  have hn : 3 ≤ 3 := by decide
  have hi : input1 0 < 3 := by decide
  have hj : input1 1 < 3 := by decide
  have d : input1 0 ≠ input1 1 := by decide
  refine ⟨_,hj,d,script1 1,⟨1,by decide,rfl,rfl⟩,?_⟩
  apply (trace_law 3 2 allOn 0 (input1 0) (script1 0) (input1 1) (script1 1) hn ⟨by unfold ltN;decide,rfl⟩ hi hj d).mpr
  exact ⟨rfl,(vote_law _ _ _ _).mp rfl,(vote_law _ _ _ _).mp rfl⟩
theorem claim_1 : Alternative 3 2 allOn menu1 (input1 0) (script1 0) := by
  exact pass_1_all

def input2 (k : Nat) : Nat := [0, 1, 1, 1, 1][k]?.getD 0
def script2 (k a : Nat) : Bool := ([[true, true, true], [false, true, false], [true, false, false], [false, true, false], [false, false, true]][k]?.getD [])[a]?.getD false
def menu2 : Scope := fun j r => ∃ k, k<5 ∧ j=input2 k ∧ r=script2 k
theorem fail_2_all : ¬ Alternative 5 3 allOn menu2 (input2 0) (script2 0) := by
  rintro ⟨j,hj,d,r,⟨u,hk,jx,rx⟩,c⟩
  subst j;subst r
  cases u
  case zero => exact d rfl
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 5 (input2 0) (input2 1) (script2 0 1) (script2 1 1) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 1 ⟨by unfold ltN; decide,rfl⟩)
    exact (show script2 1 1 ≠ false by decide) eq.2
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 5 (input2 0) (input2 2) (script2 0 0) (script2 2 0) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 0 ⟨by unfold ltN; decide,rfl⟩)
    exact (show script2 2 0 ≠ false by decide) eq.2
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 5 (input2 0) (input2 3) (script2 0 1) (script2 3 1) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 1 ⟨by unfold ltN; decide,rfl⟩)
    exact (show script2 3 1 ≠ false by decide) eq.2
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 5 (input2 0) (input2 4) (script2 0 2) (script2 4 2) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 2 ⟨by unfold ltN; decide,rfl⟩)
    exact (show script2 4 2 ≠ false by decide) eq.2
  rename_i u
  omega
theorem pass_2_0 : Alternative 5 3 (Skip 0) menu2 (input2 0) (script2 0) := by
  have hn : 3 ≤ 5 := by decide
  have hi : input2 0 < 5 := by decide
  have hj : input2 2 < 5 := by decide
  have d : input2 0 ≠ input2 2 := by decide
  refine ⟨_,hj,d,script2 2,⟨2,by decide,rfl,rfl⟩,?_⟩
  apply (trace_law 5 3 (Skip 0) 1 (input2 0) (script2 0) (input2 2) (script2 2) hn ⟨by unfold ltN;decide,rfl⟩ hi hj d).mpr
  exact ⟨rfl,(vote_law _ _ _ _).mp rfl,(vote_law _ _ _ _).mp rfl⟩
theorem pass_2_1 : Alternative 5 3 (Skip 1) menu2 (input2 0) (script2 0) := by
  have hn : 3 ≤ 5 := by decide
  have hi : input2 0 < 5 := by decide
  have hj : input2 1 < 5 := by decide
  have d : input2 0 ≠ input2 1 := by decide
  refine ⟨_,hj,d,script2 1,⟨1,by decide,rfl,rfl⟩,?_⟩
  apply (trace_law 5 3 (Skip 1) 0 (input2 0) (script2 0) (input2 1) (script2 1) hn ⟨by unfold ltN;decide,rfl⟩ hi hj d).mpr
  exact ⟨rfl,(vote_law _ _ _ _).mp rfl,(vote_law _ _ _ _).mp rfl⟩
theorem pass_2_2 : Alternative 5 3 (Skip 2) menu2 (input2 0) (script2 0) := by
  have hn : 3 ≤ 5 := by decide
  have hi : input2 0 < 5 := by decide
  have hj : input2 4 < 5 := by decide
  have d : input2 0 ≠ input2 4 := by decide
  refine ⟨_,hj,d,script2 4,⟨4,by decide,rfl,rfl⟩,?_⟩
  apply (trace_law 5 3 (Skip 2) 0 (input2 0) (script2 0) (input2 4) (script2 4) hn ⟨by unfold ltN;decide,rfl⟩ hi hj d).mpr
  exact ⟨rfl,(vote_law _ _ _ _).mp rfl,(vote_law _ _ _ _).mp rfl⟩
theorem claim_2 : Trap 5 3 menu2 (input2 0) (script2 0) := by
  refine ⟨?_,fail_2_all⟩
  intro u hu; change u<3 at hu
  cases u
  case zero => exact pass_2_0
  rename_i u
  cases u
  case zero => exact pass_2_1
  rename_i u
  cases u
  case zero => exact pass_2_2
  rename_i u
  omega

def input3 (k : Nat) : Nat := [0, 0, 4, 1, 1][k]?.getD 0
def script3 (k a : Nat) : Bool := ([[true, true, true], [true, true, true], [true, true, false], [false, false, true], [false, true, false]][k]?.getD [])[a]?.getD false
def menu3 : Scope := fun j r => ∃ k, k<5 ∧ j=input3 k ∧ r=script3 k
theorem fail_3_all : ¬ Alternative 5 3 allOn menu3 (input3 0) (script3 0) := by
  rintro ⟨j,hj,d,r,⟨u,hk,jx,rx⟩,c⟩
  subst j;subst r
  cases u
  case zero => exact d rfl
  rename_i u
  cases u
  case zero => exact d rfl
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 5 (input3 0) (input3 2) (script3 0 0) (script3 2 0) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 0 ⟨by unfold ltN; decide,rfl⟩)
    exact (show (input3 2) ≠ 1 by decide) eq.1
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 5 (input3 0) (input3 3) (script3 0 2) (script3 3 2) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 2 ⟨by unfold ltN; decide,rfl⟩)
    exact (show script3 3 2 ≠ false by decide) eq.2
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 5 (input3 0) (input3 4) (script3 0 1) (script3 4 1) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 1 ⟨by unfold ltN; decide,rfl⟩)
    exact (show script3 4 1 ≠ false by decide) eq.2
  rename_i u
  omega
theorem fail_3_0 : ¬ Alternative 5 3 (Skip 0) menu3 (input3 0) (script3 0) := by
  rintro ⟨j,hj,d,r,⟨u,hk,jx,rx⟩,c⟩
  subst j;subst r
  cases u
  case zero => exact d rfl
  rename_i u
  cases u
  case zero => exact d rfl
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 5 (input3 0) (input3 2) (script3 0 1) (script3 2 1) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 1 ⟨by unfold ltN; decide,rfl⟩)
    exact (show (input3 2) ≠ 1 by decide) eq.1
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 5 (input3 0) (input3 3) (script3 0 2) (script3 3 2) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 2 ⟨by unfold ltN; decide,rfl⟩)
    exact (show script3 3 2 ≠ false by decide) eq.2
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 5 (input3 0) (input3 4) (script3 0 1) (script3 4 1) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 1 ⟨by unfold ltN; decide,rfl⟩)
    exact (show script3 4 1 ≠ false by decide) eq.2
  rename_i u
  omega
theorem pass_3_1 : Alternative 5 3 (Skip 1) menu3 (input3 0) (script3 0) := by
  have hn : 3 ≤ 5 := by decide
  have hi : input3 0 < 5 := by decide
  have hj : input3 4 < 5 := by decide
  have d : input3 0 ≠ input3 4 := by decide
  refine ⟨_,hj,d,script3 4,⟨4,by decide,rfl,rfl⟩,?_⟩
  apply (trace_law 5 3 (Skip 1) 0 (input3 0) (script3 0) (input3 4) (script3 4) hn ⟨by unfold ltN;decide,rfl⟩ hi hj d).mpr
  exact ⟨rfl,(vote_law _ _ _ _).mp rfl,(vote_law _ _ _ _).mp rfl⟩
theorem pass_3_2 : Alternative 5 3 (Skip 2) menu3 (input3 0) (script3 0) := by
  have hn : 3 ≤ 5 := by decide
  have hi : input3 0 < 5 := by decide
  have hj : input3 3 < 5 := by decide
  have d : input3 0 ≠ input3 3 := by decide
  refine ⟨_,hj,d,script3 3,⟨3,by decide,rfl,rfl⟩,?_⟩
  apply (trace_law 5 3 (Skip 2) 0 (input3 0) (script3 0) (input3 3) (script3 3) hn ⟨by unfold ltN;decide,rfl⟩ hi hj d).mpr
  exact ⟨rfl,(vote_law _ _ _ _).mp rfl,(vote_law _ _ _ _).mp rfl⟩
theorem claim_3 : both (deny (Alternative 5 3 allOn menu3 (input3 0) (script3 0))) (deny (Alternative 5 3 (Skip 0) menu3 (input3 0) (script3 0))) := by
  exact ⟨fail_3_all,fail_3_0⟩

def input4 (k : Nat) : Nat := [1, 0, 2][k]?.getD 0
def script4 (k a : Nat) : Bool := ([[true, true, false], [false, false, false], [false, false, true]][k]?.getD [])[a]?.getD false
def menu4 : Scope := fun j r => ∃ k, k<3 ∧ j=input4 k ∧ r=script4 k
theorem fail_4_all : ¬ Alternative 3 3 allOn menu4 (input4 0) (script4 0) := by
  rintro ⟨j,hj,d,r,⟨u,hk,jx,rx⟩,c⟩
  subst j;subst r
  cases u
  case zero => exact d rfl
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 3 (input4 0) (input4 1) (script4 0 0) (script4 1 0) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 0 ⟨by unfold ltN; decide,rfl⟩)
    exact (show (input4 1) ≠ 2 by decide) eq.1
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 3 (input4 0) (input4 2) (script4 0 2) (script4 2 2) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 2 ⟨by unfold ltN; decide,rfl⟩)
    exact (show (input4 2) ≠ 0 by decide) eq.1
  rename_i u
  omega
theorem fail_4_0 : ¬ Alternative 3 3 (Skip 0) menu4 (input4 0) (script4 0) := by
  rintro ⟨j,hj,d,r,⟨u,hk,jx,rx⟩,c⟩
  subst j;subst r
  cases u
  case zero => exact d rfl
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 3 (input4 0) (input4 1) (script4 0 1) (script4 1 1) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 1 ⟨by unfold ltN; decide,rfl⟩)
    exact (show (input4 1) ≠ 2 by decide) eq.1
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 3 (input4 0) (input4 2) (script4 0 2) (script4 2 2) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 2 ⟨by unfold ltN; decide,rfl⟩)
    exact (show (input4 2) ≠ 0 by decide) eq.1
  rename_i u
  omega
theorem fail_4_1 : ¬ Alternative 3 3 (Skip 1) menu4 (input4 0) (script4 0) := by
  rintro ⟨j,hj,d,r,⟨u,hk,jx,rx⟩,c⟩
  subst j;subst r
  cases u
  case zero => exact d rfl
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 3 (input4 0) (input4 1) (script4 0 0) (script4 1 0) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 0 ⟨by unfold ltN; decide,rfl⟩)
    exact (show (input4 1) ≠ 2 by decide) eq.1
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 3 (input4 0) (input4 2) (script4 0 2) (script4 2 2) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 2 ⟨by unfold ltN; decide,rfl⟩)
    exact (show (input4 2) ≠ 0 by decide) eq.1
  rename_i u
  omega
theorem pass_4_2 : Alternative 3 3 (Skip 2) menu4 (input4 0) (script4 0) := by
  have hn : 3 ≤ 3 := by decide
  have hi : input4 0 < 3 := by decide
  have hj : input4 2 < 3 := by decide
  have d : input4 0 ≠ input4 2 := by decide
  refine ⟨_,hj,d,script4 2,⟨2,by decide,rfl,rfl⟩,?_⟩
  apply (trace_law 3 3 (Skip 2) 0 (input4 0) (script4 0) (input4 2) (script4 2) hn ⟨by unfold ltN;decide,rfl⟩ hi hj d).mpr
  exact ⟨rfl,(vote_law _ _ _ _).mp rfl,(vote_law _ _ _ _).mp rfl⟩
theorem claim_4 : both (deny (Alternative 3 3 allOn menu4 (input4 0) (script4 0))) (deny (Alternative 3 3 (Skip 0) menu4 (input4 0) (script4 0))) := by
  exact ⟨fail_4_all,fail_4_0⟩

def input5 (k : Nat) : Nat := [0, 1, 1, 1][k]?.getD 0
def script5 (k a : Nat) : Bool := ([[true, true, true], [false, true, false], [false, false, true], [false, false, false]][k]?.getD [])[a]?.getD false
def menu5 : Scope := fun j r => ∃ k, k<4 ∧ j=input5 k ∧ r=script5 k
theorem pass_5_all : Alternative 5 3 allOn menu5 (input5 0) (script5 0) := by
  have hn : 3 ≤ 5 := by decide
  have hi : input5 0 < 5 := by decide
  have hj : input5 3 < 5 := by decide
  have d : input5 0 ≠ input5 3 := by decide
  refine ⟨_,hj,d,script5 3,⟨3,by decide,rfl,rfl⟩,?_⟩
  apply (trace_law 5 3 allOn 0 (input5 0) (script5 0) (input5 3) (script5 3) hn ⟨by unfold ltN;decide,rfl⟩ hi hj d).mpr
  exact ⟨rfl,(vote_law _ _ _ _).mp rfl,(vote_law _ _ _ _).mp rfl⟩
theorem claim_5 : Alternative 5 3 allOn menu5 (input5 0) (script5 0) := by
  exact pass_5_all

def input6 (k : Nat) : Nat := [0][k]?.getD 0
def script6 (k a : Nat) : Bool := ([[true, true]][k]?.getD [])[a]?.getD false
def menu6 : Scope := fun j r => ∃ k, k<1 ∧ j=input6 k ∧ r=script6 k
theorem fail_6_all : ¬ Alternative 5 2 allOn menu6 (input6 0) (script6 0) := by
  rintro ⟨j,hj,d,r,⟨u,hk,jx,rx⟩,c⟩
  subst j;subst r
  cases u
  case zero => exact d rfl
  rename_i u
  omega
theorem fail_6_0 : ¬ Alternative 5 2 (Skip 0) menu6 (input6 0) (script6 0) := by
  rintro ⟨j,hj,d,r,⟨u,hk,jx,rx⟩,c⟩
  subst j;subst r
  cases u
  case zero => exact d rfl
  rename_i u
  omega
theorem fail_6_1 : ¬ Alternative 5 2 (Skip 1) menu6 (input6 0) (script6 0) := by
  rintro ⟨j,hj,d,r,⟨u,hk,jx,rx⟩,c⟩
  subst j;subst r
  cases u
  case zero => exact d rfl
  rename_i u
  omega
theorem claim_6 : both (deny (Alternative 5 2 allOn menu6 (input6 0) (script6 0))) (deny (Alternative 5 2 (Skip 0) menu6 (input6 0) (script6 0))) := by
  exact ⟨fail_6_all,fail_6_0⟩

def input7 (k : Nat) : Nat := [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1][k]?.getD 0
def script7 (k a : Nat) : Bool := ([[true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true], [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true]][k]?.getD [])[a]?.getD false
def menu7 : Scope := fun j r => ∃ k, k<18 ∧ j=input7 k ∧ r=script7 k
theorem fail_7_all : ¬ Alternative 5 17 allOn menu7 (input7 0) (script7 0) := by
  rintro ⟨j,hj,d,r,⟨u,hk,jx,rx⟩,c⟩
  subst j;subst r
  cases u
  case zero => exact d rfl
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 5 (input7 0) (input7 1) (script7 0 0) (script7 1 0) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 0 ⟨by unfold ltN; decide,rfl⟩)
    exact (show script7 1 0 ≠ false by decide) eq.2
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 5 (input7 0) (input7 2) (script7 0 1) (script7 2 1) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 1 ⟨by unfold ltN; decide,rfl⟩)
    exact (show script7 2 1 ≠ false by decide) eq.2
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 5 (input7 0) (input7 3) (script7 0 2) (script7 3 2) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 2 ⟨by unfold ltN; decide,rfl⟩)
    exact (show script7 3 2 ≠ false by decide) eq.2
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 5 (input7 0) (input7 4) (script7 0 3) (script7 4 3) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 3 ⟨by unfold ltN; decide,rfl⟩)
    exact (show script7 4 3 ≠ false by decide) eq.2
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 5 (input7 0) (input7 5) (script7 0 4) (script7 5 4) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 4 ⟨by unfold ltN; decide,rfl⟩)
    exact (show script7 5 4 ≠ false by decide) eq.2
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 5 (input7 0) (input7 6) (script7 0 5) (script7 6 5) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 5 ⟨by unfold ltN; decide,rfl⟩)
    exact (show script7 6 5 ≠ false by decide) eq.2
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 5 (input7 0) (input7 7) (script7 0 6) (script7 7 6) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 6 ⟨by unfold ltN; decide,rfl⟩)
    exact (show script7 7 6 ≠ false by decide) eq.2
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 5 (input7 0) (input7 8) (script7 0 7) (script7 8 7) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 7 ⟨by unfold ltN; decide,rfl⟩)
    exact (show script7 8 7 ≠ false by decide) eq.2
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 5 (input7 0) (input7 9) (script7 0 8) (script7 9 8) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 8 ⟨by unfold ltN; decide,rfl⟩)
    exact (show script7 9 8 ≠ false by decide) eq.2
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 5 (input7 0) (input7 10) (script7 0 9) (script7 10 9) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 9 ⟨by unfold ltN; decide,rfl⟩)
    exact (show script7 10 9 ≠ false by decide) eq.2
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 5 (input7 0) (input7 11) (script7 0 10) (script7 11 10) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 10 ⟨by unfold ltN; decide,rfl⟩)
    exact (show script7 11 10 ≠ false by decide) eq.2
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 5 (input7 0) (input7 12) (script7 0 11) (script7 12 11) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 11 ⟨by unfold ltN; decide,rfl⟩)
    exact (show script7 12 11 ≠ false by decide) eq.2
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 5 (input7 0) (input7 13) (script7 0 12) (script7 13 12) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 12 ⟨by unfold ltN; decide,rfl⟩)
    exact (show script7 13 12 ≠ false by decide) eq.2
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 5 (input7 0) (input7 14) (script7 0 13) (script7 14 13) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 13 ⟨by unfold ltN; decide,rfl⟩)
    exact (show script7 14 13 ≠ false by decide) eq.2
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 5 (input7 0) (input7 15) (script7 0 14) (script7 15 14) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 14 ⟨by unfold ltN; decide,rfl⟩)
    exact (show script7 15 14 ≠ false by decide) eq.2
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 5 (input7 0) (input7 16) (script7 0 15) (script7 16 15) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 15 ⟨by unfold ltN; decide,rfl⟩)
    exact (show script7 16 15 ≠ false by decide) eq.2
  rename_i u
  cases u
  case zero =>
    have eq := (edge_law 5 (input7 0) (input7 17) (script7 0 16) (script7 17 16) (by unfold leN three; decide) (by unfold ltN;decide) hj d).mp (c 16 ⟨by unfold ltN; decide,rfl⟩)
    exact (show script7 17 16 ≠ false by decide) eq.2
  rename_i u
  omega
theorem pass_7_0 : Alternative 5 17 (Skip 0) menu7 (input7 0) (script7 0) := by
  have hn : 3 ≤ 5 := by decide
  have hi : input7 0 < 5 := by decide
  have hj : input7 1 < 5 := by decide
  have d : input7 0 ≠ input7 1 := by decide
  refine ⟨_,hj,d,script7 1,⟨1,by decide,rfl,rfl⟩,?_⟩
  apply (trace_law 5 17 (Skip 0) 1 (input7 0) (script7 0) (input7 1) (script7 1) hn ⟨by unfold ltN;decide,rfl⟩ hi hj d).mpr
  exact ⟨rfl,(vote_law _ _ _ _).mp rfl,(vote_law _ _ _ _).mp rfl⟩
theorem pass_7_1 : Alternative 5 17 (Skip 1) menu7 (input7 0) (script7 0) := by
  have hn : 3 ≤ 5 := by decide
  have hi : input7 0 < 5 := by decide
  have hj : input7 2 < 5 := by decide
  have d : input7 0 ≠ input7 2 := by decide
  refine ⟨_,hj,d,script7 2,⟨2,by decide,rfl,rfl⟩,?_⟩
  apply (trace_law 5 17 (Skip 1) 0 (input7 0) (script7 0) (input7 2) (script7 2) hn ⟨by unfold ltN;decide,rfl⟩ hi hj d).mpr
  exact ⟨rfl,(vote_law _ _ _ _).mp rfl,(vote_law _ _ _ _).mp rfl⟩
theorem pass_7_2 : Alternative 5 17 (Skip 2) menu7 (input7 0) (script7 0) := by
  have hn : 3 ≤ 5 := by decide
  have hi : input7 0 < 5 := by decide
  have hj : input7 3 < 5 := by decide
  have d : input7 0 ≠ input7 3 := by decide
  refine ⟨_,hj,d,script7 3,⟨3,by decide,rfl,rfl⟩,?_⟩
  apply (trace_law 5 17 (Skip 2) 0 (input7 0) (script7 0) (input7 3) (script7 3) hn ⟨by unfold ltN;decide,rfl⟩ hi hj d).mpr
  exact ⟨rfl,(vote_law _ _ _ _).mp rfl,(vote_law _ _ _ _).mp rfl⟩
theorem pass_7_3 : Alternative 5 17 (Skip 3) menu7 (input7 0) (script7 0) := by
  have hn : 3 ≤ 5 := by decide
  have hi : input7 0 < 5 := by decide
  have hj : input7 4 < 5 := by decide
  have d : input7 0 ≠ input7 4 := by decide
  refine ⟨_,hj,d,script7 4,⟨4,by decide,rfl,rfl⟩,?_⟩
  apply (trace_law 5 17 (Skip 3) 0 (input7 0) (script7 0) (input7 4) (script7 4) hn ⟨by unfold ltN;decide,rfl⟩ hi hj d).mpr
  exact ⟨rfl,(vote_law _ _ _ _).mp rfl,(vote_law _ _ _ _).mp rfl⟩
theorem pass_7_4 : Alternative 5 17 (Skip 4) menu7 (input7 0) (script7 0) := by
  have hn : 3 ≤ 5 := by decide
  have hi : input7 0 < 5 := by decide
  have hj : input7 5 < 5 := by decide
  have d : input7 0 ≠ input7 5 := by decide
  refine ⟨_,hj,d,script7 5,⟨5,by decide,rfl,rfl⟩,?_⟩
  apply (trace_law 5 17 (Skip 4) 0 (input7 0) (script7 0) (input7 5) (script7 5) hn ⟨by unfold ltN;decide,rfl⟩ hi hj d).mpr
  exact ⟨rfl,(vote_law _ _ _ _).mp rfl,(vote_law _ _ _ _).mp rfl⟩
theorem pass_7_5 : Alternative 5 17 (Skip 5) menu7 (input7 0) (script7 0) := by
  have hn : 3 ≤ 5 := by decide
  have hi : input7 0 < 5 := by decide
  have hj : input7 6 < 5 := by decide
  have d : input7 0 ≠ input7 6 := by decide
  refine ⟨_,hj,d,script7 6,⟨6,by decide,rfl,rfl⟩,?_⟩
  apply (trace_law 5 17 (Skip 5) 0 (input7 0) (script7 0) (input7 6) (script7 6) hn ⟨by unfold ltN;decide,rfl⟩ hi hj d).mpr
  exact ⟨rfl,(vote_law _ _ _ _).mp rfl,(vote_law _ _ _ _).mp rfl⟩
theorem pass_7_6 : Alternative 5 17 (Skip 6) menu7 (input7 0) (script7 0) := by
  have hn : 3 ≤ 5 := by decide
  have hi : input7 0 < 5 := by decide
  have hj : input7 7 < 5 := by decide
  have d : input7 0 ≠ input7 7 := by decide
  refine ⟨_,hj,d,script7 7,⟨7,by decide,rfl,rfl⟩,?_⟩
  apply (trace_law 5 17 (Skip 6) 0 (input7 0) (script7 0) (input7 7) (script7 7) hn ⟨by unfold ltN;decide,rfl⟩ hi hj d).mpr
  exact ⟨rfl,(vote_law _ _ _ _).mp rfl,(vote_law _ _ _ _).mp rfl⟩
theorem pass_7_7 : Alternative 5 17 (Skip 7) menu7 (input7 0) (script7 0) := by
  have hn : 3 ≤ 5 := by decide
  have hi : input7 0 < 5 := by decide
  have hj : input7 8 < 5 := by decide
  have d : input7 0 ≠ input7 8 := by decide
  refine ⟨_,hj,d,script7 8,⟨8,by decide,rfl,rfl⟩,?_⟩
  apply (trace_law 5 17 (Skip 7) 0 (input7 0) (script7 0) (input7 8) (script7 8) hn ⟨by unfold ltN;decide,rfl⟩ hi hj d).mpr
  exact ⟨rfl,(vote_law _ _ _ _).mp rfl,(vote_law _ _ _ _).mp rfl⟩
theorem pass_7_8 : Alternative 5 17 (Skip 8) menu7 (input7 0) (script7 0) := by
  have hn : 3 ≤ 5 := by decide
  have hi : input7 0 < 5 := by decide
  have hj : input7 9 < 5 := by decide
  have d : input7 0 ≠ input7 9 := by decide
  refine ⟨_,hj,d,script7 9,⟨9,by decide,rfl,rfl⟩,?_⟩
  apply (trace_law 5 17 (Skip 8) 0 (input7 0) (script7 0) (input7 9) (script7 9) hn ⟨by unfold ltN;decide,rfl⟩ hi hj d).mpr
  exact ⟨rfl,(vote_law _ _ _ _).mp rfl,(vote_law _ _ _ _).mp rfl⟩
theorem pass_7_9 : Alternative 5 17 (Skip 9) menu7 (input7 0) (script7 0) := by
  have hn : 3 ≤ 5 := by decide
  have hi : input7 0 < 5 := by decide
  have hj : input7 10 < 5 := by decide
  have d : input7 0 ≠ input7 10 := by decide
  refine ⟨_,hj,d,script7 10,⟨10,by decide,rfl,rfl⟩,?_⟩
  apply (trace_law 5 17 (Skip 9) 0 (input7 0) (script7 0) (input7 10) (script7 10) hn ⟨by unfold ltN;decide,rfl⟩ hi hj d).mpr
  exact ⟨rfl,(vote_law _ _ _ _).mp rfl,(vote_law _ _ _ _).mp rfl⟩
theorem pass_7_10 : Alternative 5 17 (Skip 10) menu7 (input7 0) (script7 0) := by
  have hn : 3 ≤ 5 := by decide
  have hi : input7 0 < 5 := by decide
  have hj : input7 11 < 5 := by decide
  have d : input7 0 ≠ input7 11 := by decide
  refine ⟨_,hj,d,script7 11,⟨11,by decide,rfl,rfl⟩,?_⟩
  apply (trace_law 5 17 (Skip 10) 0 (input7 0) (script7 0) (input7 11) (script7 11) hn ⟨by unfold ltN;decide,rfl⟩ hi hj d).mpr
  exact ⟨rfl,(vote_law _ _ _ _).mp rfl,(vote_law _ _ _ _).mp rfl⟩
theorem pass_7_11 : Alternative 5 17 (Skip 11) menu7 (input7 0) (script7 0) := by
  have hn : 3 ≤ 5 := by decide
  have hi : input7 0 < 5 := by decide
  have hj : input7 12 < 5 := by decide
  have d : input7 0 ≠ input7 12 := by decide
  refine ⟨_,hj,d,script7 12,⟨12,by decide,rfl,rfl⟩,?_⟩
  apply (trace_law 5 17 (Skip 11) 0 (input7 0) (script7 0) (input7 12) (script7 12) hn ⟨by unfold ltN;decide,rfl⟩ hi hj d).mpr
  exact ⟨rfl,(vote_law _ _ _ _).mp rfl,(vote_law _ _ _ _).mp rfl⟩
theorem pass_7_12 : Alternative 5 17 (Skip 12) menu7 (input7 0) (script7 0) := by
  have hn : 3 ≤ 5 := by decide
  have hi : input7 0 < 5 := by decide
  have hj : input7 13 < 5 := by decide
  have d : input7 0 ≠ input7 13 := by decide
  refine ⟨_,hj,d,script7 13,⟨13,by decide,rfl,rfl⟩,?_⟩
  apply (trace_law 5 17 (Skip 12) 0 (input7 0) (script7 0) (input7 13) (script7 13) hn ⟨by unfold ltN;decide,rfl⟩ hi hj d).mpr
  exact ⟨rfl,(vote_law _ _ _ _).mp rfl,(vote_law _ _ _ _).mp rfl⟩
theorem pass_7_13 : Alternative 5 17 (Skip 13) menu7 (input7 0) (script7 0) := by
  have hn : 3 ≤ 5 := by decide
  have hi : input7 0 < 5 := by decide
  have hj : input7 14 < 5 := by decide
  have d : input7 0 ≠ input7 14 := by decide
  refine ⟨_,hj,d,script7 14,⟨14,by decide,rfl,rfl⟩,?_⟩
  apply (trace_law 5 17 (Skip 13) 0 (input7 0) (script7 0) (input7 14) (script7 14) hn ⟨by unfold ltN;decide,rfl⟩ hi hj d).mpr
  exact ⟨rfl,(vote_law _ _ _ _).mp rfl,(vote_law _ _ _ _).mp rfl⟩
theorem pass_7_14 : Alternative 5 17 (Skip 14) menu7 (input7 0) (script7 0) := by
  have hn : 3 ≤ 5 := by decide
  have hi : input7 0 < 5 := by decide
  have hj : input7 15 < 5 := by decide
  have d : input7 0 ≠ input7 15 := by decide
  refine ⟨_,hj,d,script7 15,⟨15,by decide,rfl,rfl⟩,?_⟩
  apply (trace_law 5 17 (Skip 14) 0 (input7 0) (script7 0) (input7 15) (script7 15) hn ⟨by unfold ltN;decide,rfl⟩ hi hj d).mpr
  exact ⟨rfl,(vote_law _ _ _ _).mp rfl,(vote_law _ _ _ _).mp rfl⟩
theorem pass_7_15 : Alternative 5 17 (Skip 15) menu7 (input7 0) (script7 0) := by
  have hn : 3 ≤ 5 := by decide
  have hi : input7 0 < 5 := by decide
  have hj : input7 16 < 5 := by decide
  have d : input7 0 ≠ input7 16 := by decide
  refine ⟨_,hj,d,script7 16,⟨16,by decide,rfl,rfl⟩,?_⟩
  apply (trace_law 5 17 (Skip 15) 0 (input7 0) (script7 0) (input7 16) (script7 16) hn ⟨by unfold ltN;decide,rfl⟩ hi hj d).mpr
  exact ⟨rfl,(vote_law _ _ _ _).mp rfl,(vote_law _ _ _ _).mp rfl⟩
theorem pass_7_16 : Alternative 5 17 (Skip 16) menu7 (input7 0) (script7 0) := by
  have hn : 3 ≤ 5 := by decide
  have hi : input7 0 < 5 := by decide
  have hj : input7 17 < 5 := by decide
  have d : input7 0 ≠ input7 17 := by decide
  refine ⟨_,hj,d,script7 17,⟨17,by decide,rfl,rfl⟩,?_⟩
  apply (trace_law 5 17 (Skip 16) 0 (input7 0) (script7 0) (input7 17) (script7 17) hn ⟨by unfold ltN;decide,rfl⟩ hi hj d).mpr
  exact ⟨rfl,(vote_law _ _ _ _).mp rfl,(vote_law _ _ _ _).mp rfl⟩
theorem claim_7 : Trap 5 17 menu7 (input7 0) (script7 0) := by
  refine ⟨?_,fail_7_all⟩
  intro u hu; change u<17 at hu
  cases u
  case zero => exact pass_7_0
  rename_i u
  cases u
  case zero => exact pass_7_1
  rename_i u
  cases u
  case zero => exact pass_7_2
  rename_i u
  cases u
  case zero => exact pass_7_3
  rename_i u
  cases u
  case zero => exact pass_7_4
  rename_i u
  cases u
  case zero => exact pass_7_5
  rename_i u
  cases u
  case zero => exact pass_7_6
  rename_i u
  cases u
  case zero => exact pass_7_7
  rename_i u
  cases u
  case zero => exact pass_7_8
  rename_i u
  cases u
  case zero => exact pass_7_9
  rename_i u
  cases u
  case zero => exact pass_7_10
  rename_i u
  cases u
  case zero => exact pass_7_11
  rename_i u
  cases u
  case zero => exact pass_7_12
  rename_i u
  cases u
  case zero => exact pass_7_13
  rename_i u
  cases u
  case zero => exact pass_7_14
  rename_i u
  cases u
  case zero => exact pass_7_15
  rename_i u
  cases u
  case zero => exact pass_7_16
  rename_i u
  omega
