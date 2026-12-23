import FirstPages
namespace Window.Shorter
open Window.Rung
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 65000

def r52x0 : List Seed := [⟨0,0,0⟩,⟨33,1,2⟩,⟨34,2,4⟩,⟨35,4,8⟩]
def r52x1 : List Seed := [⟨355,4,8⟩,⟨196,3,6⟩,⟨36,3,6⟩,⟨5,1,2⟩]
def r52x2 : List Seed := [⟨37,1,2⟩,⟨6,1,2⟩,⟨38,1,2⟩,⟨7,1,2⟩]
def r52x3 : List Seed := [⟨39,1,2⟩,⟨8,1,2⟩,⟨40,1,2⟩,⟨9,4,8⟩]
def r52x4 : List Seed := [⟨41,5,10⟩,⟨105,5,10⟩,⟨10,2,4⟩,⟨42,2,4⟩]
def r52x5 : List Seed := [⟨11,2,4⟩,⟨43,2,4⟩,⟨12,2,4⟩,⟨44,2,4⟩]
def r52x6 : List Seed := [⟨13,1,2⟩,⟨45,1,2⟩,⟨14,1,2⟩,⟨46,1,2⟩]
def r52x7 : List Seed := [⟨15,1,2⟩,⟨47,1,2⟩,⟨16,1,2⟩,⟨48,1,2⟩]
def r52x8 : List Seed := [⟨17,2,4⟩,⟨49,2,4⟩,⟨18,7,14⟩,⟨2322,7,14⟩]
def r52x9 : List Seed := [⟨50,4,8⟩,⟨19,3,6⟩,⟨51,3,6⟩,⟨20,3,6⟩]
def r52x10 : List Seed := [⟨52,3,6⟩,⟨21,0,0⟩,⟨22,0,0⟩,⟨23,0,0⟩]
def r52x11 : List Seed := [⟨24,0,0⟩,⟨25,2,4⟩,⟨26,1,2⟩,⟨27,1,2⟩]
def r52x12 : List Seed := [⟨28,1,2⟩,⟨29,0,0⟩,⟨30,0,0⟩,⟨31,0,0⟩]

theorem table52 : seeds 52 32=r52x0 ++ r52x1 ++ r52x2 ++ r52x3 ++ r52x4 ++ r52x5 ++ r52x6 ++ r52x7 ++ r52x8 ++ r52x9 ++ r52x10 ++ r52x11 ++ r52x12 := by decide +kernel

theorem ok52x0 : r52x0.all (line 52)=true := by decide +kernel
theorem ok52x1 : r52x1.all (line 52)=true := by decide +kernel
theorem ok52x2 : r52x2.all (line 52)=true := by decide +kernel
theorem ok52x3 : r52x3.all (line 52)=true := by decide +kernel
theorem ok52x4 : r52x4.all (line 52)=true := by decide +kernel
theorem ok52x5 : r52x5.all (line 52)=true := by decide +kernel
theorem ok52x6 : r52x6.all (line 52)=true := by decide +kernel
theorem ok52x7 : r52x7.all (line 52)=true := by decide +kernel
theorem ok52x8 : r52x8.all (line 52)=true := by decide +kernel
theorem ok52x9 : r52x9.all (line 52)=true := by decide +kernel
theorem ok52x10 : r52x10.all (line 52)=true := by decide +kernel
theorem ok52x11 : r52x11.all (line 52)=true := by decide +kernel
theorem ok52x12 : r52x12.all (line 52)=true := by decide +kernel

theorem checked52 : Panel 52 := by
  refine ⟨by decide +kernel,?_⟩
  simp only [page,table52,List.all_append,ok52x0,ok52x1,ok52x2,ok52x3,ok52x4,ok52x5,ok52x6,ok52x7,ok52x8,ok52x9,ok52x10,ok52x11,ok52x12,Bool.and_true]

end Window.Shorter
