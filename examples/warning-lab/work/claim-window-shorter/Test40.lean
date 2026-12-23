import FirstPages
namespace Window.Shorter
open Window.Rung
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 65000

def r40x0 : List Seed := [⟨0,0,0⟩,⟨33,1,2⟩,⟨34,4,8⟩,⟨418,4,8⟩]
def r40x1 : List Seed := [⟨67,2,4⟩,⟨35,2,4⟩,⟨4,2,4⟩,⟨36,2,4⟩]
def r40x2 : List Seed := [⟨5,2,4⟩,⟨37,2,4⟩,⟨6,2,4⟩,⟨38,2,4⟩]
def r40x3 : List Seed := [⟨7,2,4⟩,⟨39,2,4⟩,⟨8,2,4⟩,⟨40,2,4⟩]
def r40x4 : List Seed := [⟨9,0,0⟩,⟨10,0,0⟩,⟨11,0,0⟩,⟨12,0,0⟩]
def r40x5 : List Seed := [⟨13,0,0⟩,⟨14,0,0⟩,⟨15,0,0⟩,⟨16,0,0⟩]
def r40x6 : List Seed := [⟨17,3,6⟩,⟨81,3,6⟩,⟨18,1,2⟩,⟨19,1,2⟩]
def r40x7 : List Seed := [⟨20,1,2⟩,⟨21,1,2⟩,⟨22,1,2⟩,⟨23,1,2⟩]
def r40x8 : List Seed := [⟨24,1,2⟩,⟨25,0,0⟩,⟨26,0,0⟩,⟨27,0,0⟩]
def r40x9 : List Seed := [⟨28,0,0⟩,⟨29,0,0⟩,⟨30,0,0⟩,⟨31,0,0⟩]

theorem table40 : seeds 40 32=r40x0 ++ r40x1 ++ r40x2 ++ r40x3 ++ r40x4 ++ r40x5 ++ r40x6 ++ r40x7 ++ r40x8 ++ r40x9 := by decide +kernel

theorem ok40x0 : r40x0.all (line 40)=true := by decide +kernel
theorem ok40x1 : r40x1.all (line 40)=true := by decide +kernel
theorem ok40x2 : r40x2.all (line 40)=true := by decide +kernel
theorem ok40x3 : r40x3.all (line 40)=true := by decide +kernel
theorem ok40x4 : r40x4.all (line 40)=true := by decide +kernel
theorem ok40x5 : r40x5.all (line 40)=true := by decide +kernel
theorem ok40x6 : r40x6.all (line 40)=true := by decide +kernel
theorem ok40x7 : r40x7.all (line 40)=true := by decide +kernel
theorem ok40x8 : r40x8.all (line 40)=true := by decide +kernel
theorem ok40x9 : r40x9.all (line 40)=true := by decide +kernel

theorem checked40 : Panel 40 := by
  refine ⟨by decide +kernel,?_⟩
  simp only [page,table40,List.all_append,ok40x0,ok40x1,ok40x2,ok40x3,ok40x4,ok40x5,ok40x6,ok40x7,ok40x8,ok40x9,Bool.and_true]

end Window.Shorter
