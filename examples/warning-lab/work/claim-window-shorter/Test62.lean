import FirstPages
namespace Window.Shorter
open Window.Rung
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 65000

def r62x0 : List Seed := [⟨0,0,0⟩,⟨33,1,2⟩,⟨34,2,4⟩,⟨35,4,8⟩]
def r62x1 : List Seed := [⟨227,4,8⟩,⟨196,3,6⟩,⟨36,3,6⟩,⟨37,8,16⟩]
def r62x2 : List Seed := [⟨7973,8,16⟩,⟨134,4,8⟩,⟨38,4,8⟩,⟨7,2,4⟩]
def r62x3 : List Seed := [⟨39,2,4⟩,⟨8,2,4⟩,⟨40,2,4⟩,⟨9,3,6⟩]
def r62x4 : List Seed := [⟨41,3,6⟩,⟨2314,7,14⟩,⟨714,7,14⟩,⟨42,6,12⟩]
def r62x5 : List Seed := [⟨11,3,6⟩,⟨43,3,6⟩,⟨12,3,6⟩,⟨44,3,6⟩]
def r62x6 : List Seed := [⟨13,6,12⟩,⟨45,6,12⟩,⟨14,4,8⟩,⟨46,4,8⟩]
def r62x7 : List Seed := [⟨15,1,2⟩,⟨47,1,2⟩,⟨16,1,2⟩,⟨48,1,2⟩]
def r62x8 : List Seed := [⟨17,2,4⟩,⟨49,2,4⟩,⟨18,3,6⟩,⟨50,3,6⟩]
def r62x9 : List Seed := [⟨19,3,6⟩,⟨51,3,6⟩,⟨20,3,6⟩,⟨52,3,6⟩]
def r62x10 : List Seed := [⟨21,5,10⟩,⟨53,5,10⟩,⟨22,4,8⟩,⟨54,4,8⟩]
def r62x11 : List Seed := [⟨23,2,4⟩,⟨55,2,4⟩,⟨24,2,4⟩,⟨56,2,4⟩]
def r62x12 : List Seed := [⟨25,3,6⟩,⟨57,3,6⟩,⟨26,5,10⟩,⟨58,5,10⟩]
def r62x13 : List Seed := [⟨27,3,6⟩,⟨59,3,6⟩,⟨28,3,6⟩,⟨60,3,6⟩]
def r62x14 : List Seed := [⟨29,7,14⟩,⟨61,8,16⟩,⟨125,8,16⟩,⟨30,4,8⟩]
def r62x15 : List Seed := [⟨62,4,8⟩,⟨31,0,0⟩]

theorem table62 : seeds 62 32=r62x0 ++ r62x1 ++ r62x2 ++ r62x3 ++ r62x4 ++ r62x5 ++ r62x6 ++ r62x7 ++ r62x8 ++ r62x9 ++ r62x10 ++ r62x11 ++ r62x12 ++ r62x13 ++ r62x14 ++ r62x15 := by decide +kernel

theorem ok62x0 : r62x0.all (line 62)=true := by decide +kernel
theorem ok62x1 : r62x1.all (line 62)=true := by decide +kernel
theorem ok62x2 : r62x2.all (line 62)=true := by decide +kernel
theorem ok62x3 : r62x3.all (line 62)=true := by decide +kernel
theorem ok62x4 : r62x4.all (line 62)=true := by decide +kernel
theorem ok62x5 : r62x5.all (line 62)=true := by decide +kernel
theorem ok62x6 : r62x6.all (line 62)=true := by decide +kernel
theorem ok62x7 : r62x7.all (line 62)=true := by decide +kernel
theorem ok62x8 : r62x8.all (line 62)=true := by decide +kernel
theorem ok62x9 : r62x9.all (line 62)=true := by decide +kernel
theorem ok62x10 : r62x10.all (line 62)=true := by decide +kernel
theorem ok62x11 : r62x11.all (line 62)=true := by decide +kernel
theorem ok62x12 : r62x12.all (line 62)=true := by decide +kernel
theorem ok62x13 : r62x13.all (line 62)=true := by decide +kernel
theorem ok62x14 : r62x14.all (line 62)=true := by decide +kernel
theorem ok62x15 : r62x15.all (line 62)=true := by decide +kernel

theorem checked62 : Panel 62 := by
  refine ⟨by decide +kernel,?_⟩
  simp only [page,table62,List.all_append,ok62x0,ok62x1,ok62x2,ok62x3,ok62x4,ok62x5,ok62x6,ok62x7,ok62x8,ok62x9,ok62x10,ok62x11,ok62x12,ok62x13,ok62x14,ok62x15,Bool.and_true]

end Window.Shorter
