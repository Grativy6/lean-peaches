import FirstPages
namespace Window.Shorter
open Window.Rung
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 65000

def r42x0 : List Seed := [⟨0,0,0⟩,⟨33,1,2⟩,⟨34,2,4⟩,⟨67,2,4⟩]
def r42x1 : List Seed := [⟨35,2,4⟩,⟨4,2,4⟩,⟨36,2,4⟩,⟨37,7,14⟩]
def r42x2 : List Seed := [⟨1445,7,14⟩,⟨6,3,6⟩,⟨38,3,6⟩,⟨7,2,4⟩]
def r42x3 : List Seed := [⟨39,2,4⟩,⟨8,2,4⟩,⟨40,2,4⟩,⟨9,3,6⟩]
def r42x4 : List Seed := [⟨41,3,6⟩,⟨10,5,10⟩,⟨42,5,10⟩,⟨11,0,0⟩]
def r42x5 : List Seed := [⟨12,0,0⟩,⟨13,2,4⟩,⟨14,1,2⟩,⟨15,0,0⟩]
def r42x6 : List Seed := [⟨16,0,0⟩,⟨17,1,2⟩,⟨18,2,4⟩,⟨19,1,2⟩]
def r42x7 : List Seed := [⟨20,1,2⟩,⟨21,6,12⟩,⟨85,6,12⟩,⟨22,2,4⟩]
def r42x8 : List Seed := [⟨23,1,2⟩,⟨24,1,2⟩,⟨25,2,4⟩,⟨26,5,10⟩]
def r42x9 : List Seed := [⟨378,5,10⟩,⟨27,0,0⟩,⟨28,0,0⟩,⟨29,2,4⟩]
def r42x10 : List Seed := [⟨30,1,2⟩,⟨31,0,0⟩]

theorem table42 : seeds 42 32=r42x0 ++ r42x1 ++ r42x2 ++ r42x3 ++ r42x4 ++ r42x5 ++ r42x6 ++ r42x7 ++ r42x8 ++ r42x9 ++ r42x10 := by decide +kernel

theorem ok42x0 : r42x0.all (line 42)=true := by decide +kernel
theorem ok42x1 : r42x1.all (line 42)=true := by decide +kernel
theorem ok42x2 : r42x2.all (line 42)=true := by decide +kernel
theorem ok42x3 : r42x3.all (line 42)=true := by decide +kernel
theorem ok42x4 : r42x4.all (line 42)=true := by decide +kernel
theorem ok42x5 : r42x5.all (line 42)=true := by decide +kernel
theorem ok42x6 : r42x6.all (line 42)=true := by decide +kernel
theorem ok42x7 : r42x7.all (line 42)=true := by decide +kernel
theorem ok42x8 : r42x8.all (line 42)=true := by decide +kernel
theorem ok42x9 : r42x9.all (line 42)=true := by decide +kernel
theorem ok42x10 : r42x10.all (line 42)=true := by decide +kernel

theorem checked42 : Panel 42 := by
  refine ⟨by decide +kernel,?_⟩
  simp only [page,table42,List.all_append,ok42x0,ok42x1,ok42x2,ok42x3,ok42x4,ok42x5,ok42x6,ok42x7,ok42x8,ok42x9,ok42x10,Bool.and_true]

end Window.Shorter
