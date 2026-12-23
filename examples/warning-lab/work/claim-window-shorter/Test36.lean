import FirstPages
namespace Window.Shorter
open Window.Rung
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 65000

def r36x0 : List Seed := [⟨0,0,0⟩,⟨33,1,2⟩,⟨34,2,4⟩,⟨35,4,8⟩]
def r36x1 : List Seed := [⟨227,4,8⟩,⟨196,3,6⟩,⟨36,3,6⟩,⟨5,0,0⟩]
def r36x2 : List Seed := [⟨6,0,0⟩,⟨7,0,0⟩,⟨8,0,0⟩,⟨9,4,8⟩]
def r36x3 : List Seed := [⟨73,4,8⟩,⟨10,1,2⟩,⟨11,1,2⟩,⟨12,1,2⟩]
def r36x4 : List Seed := [⟨13,0,0⟩,⟨14,0,0⟩,⟨15,0,0⟩,⟨16,0,0⟩]
def r36x5 : List Seed := [⟨17,1,2⟩,⟨18,4,8⟩,⟨210,4,8⟩,⟨19,2,4⟩]
def r36x6 : List Seed := [⟨20,2,4⟩,⟨21,0,0⟩,⟨22,0,0⟩,⟨23,0,0⟩]
def r36x7 : List Seed := [⟨24,0,0⟩,⟨25,2,4⟩,⟨26,1,2⟩,⟨27,1,2⟩]
def r36x8 : List Seed := [⟨28,1,2⟩,⟨29,0,0⟩,⟨30,0,0⟩,⟨31,0,0⟩]

theorem table36 : seeds 36 32=r36x0 ++ r36x1 ++ r36x2 ++ r36x3 ++ r36x4 ++ r36x5 ++ r36x6 ++ r36x7 ++ r36x8 := by decide +kernel

theorem ok36x0 : r36x0.all (line 36)=true := by decide +kernel
theorem ok36x1 : r36x1.all (line 36)=true := by decide +kernel
theorem ok36x2 : r36x2.all (line 36)=true := by decide +kernel
theorem ok36x3 : r36x3.all (line 36)=true := by decide +kernel
theorem ok36x4 : r36x4.all (line 36)=true := by decide +kernel
theorem ok36x5 : r36x5.all (line 36)=true := by decide +kernel
theorem ok36x6 : r36x6.all (line 36)=true := by decide +kernel
theorem ok36x7 : r36x7.all (line 36)=true := by decide +kernel
theorem ok36x8 : r36x8.all (line 36)=true := by decide +kernel

theorem checked36 : Panel 36 := by
  refine ⟨by decide +kernel,?_⟩
  simp only [page,table36,List.all_append,ok36x0,ok36x1,ok36x2,ok36x3,ok36x4,ok36x5,ok36x6,ok36x7,ok36x8,Bool.and_true]

end Window.Shorter
