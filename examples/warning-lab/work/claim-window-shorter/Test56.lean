import FirstPages
namespace Window.Shorter
open Window.Rung
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 65000

def r56x0 : List Seed := [⟨0,0,0⟩,⟨33,1,2⟩,⟨34,3,6⟩,⟨226,3,6⟩]
def r56x1 : List Seed := [⟨67,2,4⟩,⟨35,2,4⟩,⟨4,2,4⟩,⟨36,2,4⟩]
def r56x2 : List Seed := [⟨5,2,4⟩,⟨37,2,4⟩,⟨6,2,4⟩,⟨38,2,4⟩]
def r56x3 : List Seed := [⟨7,2,4⟩,⟨39,2,4⟩,⟨8,2,4⟩,⟨40,2,4⟩]
def r56x4 : List Seed := [⟨9,1,2⟩,⟨41,1,2⟩,⟨10,1,2⟩,⟨42,1,2⟩]
def r56x5 : List Seed := [⟨11,1,2⟩,⟨43,1,2⟩,⟨12,1,2⟩,⟨44,1,2⟩]
def r56x6 : List Seed := [⟨13,1,2⟩,⟨45,1,2⟩,⟨14,1,2⟩,⟨46,1,2⟩]
def r56x7 : List Seed := [⟨15,1,2⟩,⟨47,1,2⟩,⟨16,1,2⟩,⟨48,1,2⟩]
def r56x8 : List Seed := [⟨17,3,6⟩,⟨49,4,8⟩,⟨113,4,8⟩,⟨18,2,4⟩]
def r56x9 : List Seed := [⟨50,2,4⟩,⟨19,2,4⟩,⟨51,2,4⟩,⟨20,2,4⟩]
def r56x10 : List Seed := [⟨52,2,4⟩,⟨21,2,4⟩,⟨53,2,4⟩,⟨22,2,4⟩]
def r56x11 : List Seed := [⟨54,2,4⟩,⟨23,2,4⟩,⟨55,2,4⟩,⟨24,2,4⟩]
def r56x12 : List Seed := [⟨56,2,4⟩,⟨25,0,0⟩,⟨26,0,0⟩,⟨27,0,0⟩]
def r56x13 : List Seed := [⟨28,0,0⟩,⟨29,0,0⟩,⟨30,0,0⟩,⟨31,0,0⟩]

theorem table56 : seeds 56 32=r56x0 ++ r56x1 ++ r56x2 ++ r56x3 ++ r56x4 ++ r56x5 ++ r56x6 ++ r56x7 ++ r56x8 ++ r56x9 ++ r56x10 ++ r56x11 ++ r56x12 ++ r56x13 := by decide +kernel

theorem ok56x0 : r56x0.all (line 56)=true := by decide +kernel
theorem ok56x1 : r56x1.all (line 56)=true := by decide +kernel
theorem ok56x2 : r56x2.all (line 56)=true := by decide +kernel
theorem ok56x3 : r56x3.all (line 56)=true := by decide +kernel
theorem ok56x4 : r56x4.all (line 56)=true := by decide +kernel
theorem ok56x5 : r56x5.all (line 56)=true := by decide +kernel
theorem ok56x6 : r56x6.all (line 56)=true := by decide +kernel
theorem ok56x7 : r56x7.all (line 56)=true := by decide +kernel
theorem ok56x8 : r56x8.all (line 56)=true := by decide +kernel
theorem ok56x9 : r56x9.all (line 56)=true := by decide +kernel
theorem ok56x10 : r56x10.all (line 56)=true := by decide +kernel
theorem ok56x11 : r56x11.all (line 56)=true := by decide +kernel
theorem ok56x12 : r56x12.all (line 56)=true := by decide +kernel
theorem ok56x13 : r56x13.all (line 56)=true := by decide +kernel

theorem checked56 : Panel 56 := by
  refine ⟨by decide +kernel,?_⟩
  simp only [page,table56,List.all_append,ok56x0,ok56x1,ok56x2,ok56x3,ok56x4,ok56x5,ok56x6,ok56x7,ok56x8,ok56x9,ok56x10,ok56x11,ok56x12,ok56x13,Bool.and_true]

end Window.Shorter
