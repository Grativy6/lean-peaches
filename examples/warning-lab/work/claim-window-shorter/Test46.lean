import FirstPages
namespace Window.Shorter
open Window.Rung
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 65000

def r46x0 : List Seed := [⟨0,0,0⟩,⟨33,1,2⟩,⟨34,2,4⟩,⟨35,4,8⟩]
def r46x1 : List Seed := [⟨355,4,8⟩,⟨196,3,6⟩,⟨36,3,6⟩,⟨37,8,16⟩]
def r46x2 : List Seed := [⟨805,8,16⟩,⟨134,4,8⟩,⟨38,4,8⟩,⟨7,2,4⟩]
def r46x3 : List Seed := [⟨39,2,4⟩,⟨8,2,4⟩,⟨40,2,4⟩,⟨9,3,6⟩]
def r46x4 : List Seed := [⟨41,3,6⟩,⟨42,6,12⟩,⟨11,3,6⟩,⟨43,3,6⟩]
def r46x5 : List Seed := [⟨12,3,6⟩,⟨44,3,6⟩,⟨13,6,12⟩,⟨45,6,12⟩]
def r46x6 : List Seed := [⟨14,4,8⟩,⟨46,4,8⟩,⟨15,0,0⟩,⟨16,0,0⟩]
def r46x7 : List Seed := [⟨17,1,2⟩,⟨18,2,4⟩,⟨19,2,4⟩,⟨20,2,4⟩]
def r46x8 : List Seed := [⟨21,4,8⟩,⟨22,3,6⟩,⟨23,1,2⟩,⟨24,1,2⟩]
def r46x9 : List Seed := [⟨25,2,4⟩,⟨26,4,8⟩,⟨27,2,4⟩,⟨28,2,4⟩]
def r46x10 : List Seed := [⟨29,7,14⟩,⟨93,7,14⟩,⟨30,3,6⟩,⟨31,0,0⟩]

theorem table46 : seeds 46 32=r46x0 ++ r46x1 ++ r46x2 ++ r46x3 ++ r46x4 ++ r46x5 ++ r46x6 ++ r46x7 ++ r46x8 ++ r46x9 ++ r46x10 := by decide +kernel

theorem ok46x0 : r46x0.all (line 46)=true := by decide +kernel
theorem ok46x1 : r46x1.all (line 46)=true := by decide +kernel
theorem ok46x2 : r46x2.all (line 46)=true := by decide +kernel
theorem ok46x3 : r46x3.all (line 46)=true := by decide +kernel
theorem ok46x4 : r46x4.all (line 46)=true := by decide +kernel
theorem ok46x5 : r46x5.all (line 46)=true := by decide +kernel
theorem ok46x6 : r46x6.all (line 46)=true := by decide +kernel
theorem ok46x7 : r46x7.all (line 46)=true := by decide +kernel
theorem ok46x8 : r46x8.all (line 46)=true := by decide +kernel
theorem ok46x9 : r46x9.all (line 46)=true := by decide +kernel
theorem ok46x10 : r46x10.all (line 46)=true := by decide +kernel

theorem checked46 : Panel 46 := by
  refine ⟨by decide +kernel,?_⟩
  simp only [page,table46,List.all_append,ok46x0,ok46x1,ok46x2,ok46x3,ok46x4,ok46x5,ok46x6,ok46x7,ok46x8,ok46x9,ok46x10,Bool.and_true]

end Window.Shorter
