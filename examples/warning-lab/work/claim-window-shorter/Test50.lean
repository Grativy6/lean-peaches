import FirstPages
namespace Window.Shorter
open Window.Rung
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 65000

def r50x0 : List Seed := [⟨0,0,0⟩,⟨33,1,2⟩,⟨34,2,4⟩,⟨3,1,2⟩]
def r50x1 : List Seed := [⟨35,1,2⟩,⟨4,1,2⟩,⟨36,1,2⟩,⟨37,8,16⟩]
def r50x2 : List Seed := [⟨1957,8,16⟩,⟨101,7,14⟩,⟨6,2,4⟩,⟨38,2,4⟩]
def r50x3 : List Seed := [⟨7,1,2⟩,⟨39,1,2⟩,⟨8,1,2⟩,⟨40,1,2⟩]
def r50x4 : List Seed := [⟨9,2,4⟩,⟨41,2,4⟩,⟨10,4,8⟩,⟨42,4,8⟩]
def r50x5 : List Seed := [⟨11,1,2⟩,⟨43,1,2⟩,⟨12,1,2⟩,⟨44,1,2⟩]
def r50x6 : List Seed := [⟨13,3,6⟩,⟨45,3,6⟩,⟨14,2,4⟩,⟨46,2,4⟩]
def r50x7 : List Seed := [⟨15,1,2⟩,⟨47,1,2⟩,⟨16,1,2⟩,⟨48,1,2⟩]
def r50x8 : List Seed := [⟨17,2,4⟩,⟨49,2,4⟩,⟨18,3,6⟩,⟨50,3,6⟩]
def r50x9 : List Seed := [⟨19,0,0⟩,⟨20,0,0⟩,⟨21,3,6⟩,⟨22,1,2⟩]
def r50x10 : List Seed := [⟨23,0,0⟩,⟨24,0,0⟩,⟨25,1,2⟩,⟨26,8,16⟩]
def r50x11 : List Seed := [⟨5658,8,16⟩,⟨27,0,0⟩,⟨28,0,0⟩,⟨29,2,4⟩]
def r50x12 : List Seed := [⟨30,1,2⟩,⟨31,0,0⟩]

theorem table50 : seeds 50 32=r50x0 ++ r50x1 ++ r50x2 ++ r50x3 ++ r50x4 ++ r50x5 ++ r50x6 ++ r50x7 ++ r50x8 ++ r50x9 ++ r50x10 ++ r50x11 ++ r50x12 := by decide +kernel

theorem ok50x0 : r50x0.all (line 50)=true := by decide +kernel
theorem ok50x1 : r50x1.all (line 50)=true := by decide +kernel
theorem ok50x2 : r50x2.all (line 50)=true := by decide +kernel
theorem ok50x3 : r50x3.all (line 50)=true := by decide +kernel
theorem ok50x4 : r50x4.all (line 50)=true := by decide +kernel
theorem ok50x5 : r50x5.all (line 50)=true := by decide +kernel
theorem ok50x6 : r50x6.all (line 50)=true := by decide +kernel
theorem ok50x7 : r50x7.all (line 50)=true := by decide +kernel
theorem ok50x8 : r50x8.all (line 50)=true := by decide +kernel
theorem ok50x9 : r50x9.all (line 50)=true := by decide +kernel
theorem ok50x10 : r50x10.all (line 50)=true := by decide +kernel
theorem ok50x11 : r50x11.all (line 50)=true := by decide +kernel
theorem ok50x12 : r50x12.all (line 50)=true := by decide +kernel

theorem checked50 : Panel 50 := by
  refine ⟨by decide +kernel,?_⟩
  simp only [page,table50,List.all_append,ok50x0,ok50x1,ok50x2,ok50x3,ok50x4,ok50x5,ok50x6,ok50x7,ok50x8,ok50x9,ok50x10,ok50x11,ok50x12,Bool.and_true]

end Window.Shorter
