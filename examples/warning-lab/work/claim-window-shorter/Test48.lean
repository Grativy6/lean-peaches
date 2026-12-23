import FirstPages
namespace Window.Shorter
open Window.Rung
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 65000

def r48x0 : List Seed := [⟨0,0,0⟩,⟨33,2,4⟩,⟨97,2,4⟩,⟨2,1,2⟩]
def r48x1 : List Seed := [⟨34,1,2⟩,⟨3,1,2⟩,⟨35,1,2⟩,⟨4,1,2⟩]
def r48x2 : List Seed := [⟨36,1,2⟩,⟨5,1,2⟩,⟨37,1,2⟩,⟨6,1,2⟩]
def r48x3 : List Seed := [⟨38,1,2⟩,⟨7,1,2⟩,⟨39,1,2⟩,⟨8,1,2⟩]
def r48x4 : List Seed := [⟨40,1,2⟩,⟨9,1,2⟩,⟨41,1,2⟩,⟨10,1,2⟩]
def r48x5 : List Seed := [⟨42,1,2⟩,⟨11,1,2⟩,⟨43,1,2⟩,⟨12,1,2⟩]
def r48x6 : List Seed := [⟨44,1,2⟩,⟨13,1,2⟩,⟨45,1,2⟩,⟨14,1,2⟩]
def r48x7 : List Seed := [⟨46,1,2⟩,⟨15,1,2⟩,⟨47,1,2⟩,⟨16,1,2⟩]
def r48x8 : List Seed := [⟨48,1,2⟩,⟨17,0,0⟩,⟨18,0,0⟩,⟨19,0,0⟩]
def r48x9 : List Seed := [⟨20,0,0⟩,⟨21,0,0⟩,⟨22,0,0⟩,⟨23,0,0⟩]
def r48x10 : List Seed := [⟨24,0,0⟩,⟨25,0,0⟩,⟨26,0,0⟩,⟨27,0,0⟩]
def r48x11 : List Seed := [⟨28,0,0⟩,⟨29,0,0⟩,⟨30,0,0⟩,⟨31,0,0⟩]

theorem table48 : seeds 48 32=r48x0 ++ r48x1 ++ r48x2 ++ r48x3 ++ r48x4 ++ r48x5 ++ r48x6 ++ r48x7 ++ r48x8 ++ r48x9 ++ r48x10 ++ r48x11 := by decide +kernel

theorem ok48x0 : r48x0.all (line 48)=true := by decide +kernel
theorem ok48x1 : r48x1.all (line 48)=true := by decide +kernel
theorem ok48x2 : r48x2.all (line 48)=true := by decide +kernel
theorem ok48x3 : r48x3.all (line 48)=true := by decide +kernel
theorem ok48x4 : r48x4.all (line 48)=true := by decide +kernel
theorem ok48x5 : r48x5.all (line 48)=true := by decide +kernel
theorem ok48x6 : r48x6.all (line 48)=true := by decide +kernel
theorem ok48x7 : r48x7.all (line 48)=true := by decide +kernel
theorem ok48x8 : r48x8.all (line 48)=true := by decide +kernel
theorem ok48x9 : r48x9.all (line 48)=true := by decide +kernel
theorem ok48x10 : r48x10.all (line 48)=true := by decide +kernel
theorem ok48x11 : r48x11.all (line 48)=true := by decide +kernel

theorem checked48 : Panel 48 := by
  refine ⟨by decide +kernel,?_⟩
  simp only [page,table48,List.all_append,ok48x0,ok48x1,ok48x2,ok48x3,ok48x4,ok48x5,ok48x6,ok48x7,ok48x8,ok48x9,ok48x10,ok48x11,Bool.and_true]

end Window.Shorter
