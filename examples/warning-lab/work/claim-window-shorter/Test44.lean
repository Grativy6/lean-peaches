import FirstPages
namespace Window.Shorter
open Window.Rung
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 65000

def r44x0 : List Seed := [⟨0,0,0⟩,⟨33,1,2⟩,⟨34,2,4⟩,⟨35,6,12⟩]
def r44x1 : List Seed := [⟨291,6,12⟩,⟨68,3,6⟩,⟨36,3,6⟩,⟨5,2,4⟩]
def r44x2 : List Seed := [⟨37,2,4⟩,⟨6,2,4⟩,⟨38,2,4⟩,⟨7,2,4⟩]
def r44x3 : List Seed := [⟨39,2,4⟩,⟨8,2,4⟩,⟨40,2,4⟩,⟨9,4,8⟩]
def r44x4 : List Seed := [⟨41,4,8⟩,⟨10,3,6⟩,⟨42,3,6⟩,⟨11,3,6⟩]
def r44x5 : List Seed := [⟨43,3,6⟩,⟨12,3,6⟩,⟨44,3,6⟩,⟨13,0,0⟩]
def r44x6 : List Seed := [⟨14,0,0⟩,⟨15,0,0⟩,⟨16,0,0⟩,⟨17,1,2⟩]
def r44x7 : List Seed := [⟨18,3,6⟩,⟨242,3,6⟩,⟨19,2,4⟩,⟨20,2,4⟩]
def r44x8 : List Seed := [⟨21,1,2⟩,⟨22,1,2⟩,⟨23,1,2⟩,⟨24,1,2⟩]
def r44x9 : List Seed := [⟨25,5,10⟩,⟨89,5,10⟩,⟨26,2,4⟩,⟨27,2,4⟩]
def r44x10 : List Seed := [⟨28,2,4⟩,⟨29,0,0⟩,⟨30,0,0⟩,⟨31,0,0⟩]

theorem table44 : seeds 44 32=r44x0 ++ r44x1 ++ r44x2 ++ r44x3 ++ r44x4 ++ r44x5 ++ r44x6 ++ r44x7 ++ r44x8 ++ r44x9 ++ r44x10 := by decide +kernel

theorem ok44x0 : r44x0.all (line 44)=true := by decide +kernel
theorem ok44x1 : r44x1.all (line 44)=true := by decide +kernel
theorem ok44x2 : r44x2.all (line 44)=true := by decide +kernel
theorem ok44x3 : r44x3.all (line 44)=true := by decide +kernel
theorem ok44x4 : r44x4.all (line 44)=true := by decide +kernel
theorem ok44x5 : r44x5.all (line 44)=true := by decide +kernel
theorem ok44x6 : r44x6.all (line 44)=true := by decide +kernel
theorem ok44x7 : r44x7.all (line 44)=true := by decide +kernel
theorem ok44x8 : r44x8.all (line 44)=true := by decide +kernel
theorem ok44x9 : r44x9.all (line 44)=true := by decide +kernel
theorem ok44x10 : r44x10.all (line 44)=true := by decide +kernel

theorem checked44 : Panel 44 := by
  refine ⟨by decide +kernel,?_⟩
  simp only [page,table44,List.all_append,ok44x0,ok44x1,ok44x2,ok44x3,ok44x4,ok44x5,ok44x6,ok44x7,ok44x8,ok44x9,ok44x10,Bool.and_true]

end Window.Shorter
