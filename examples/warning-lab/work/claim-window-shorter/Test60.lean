import FirstPages
namespace Window.Shorter
open Window.Rung
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 65000

def r60x0 : List Seed := [⟨0,0,0⟩,⟨33,1,2⟩,⟨34,2,4⟩,⟨35,5,10⟩]
def r60x1 : List Seed := [⟨931,5,10⟩,⟨68,3,6⟩,⟨36,3,6⟩,⟨5,2,4⟩]
def r60x2 : List Seed := [⟨37,2,4⟩,⟨6,2,4⟩,⟨38,2,4⟩,⟨7,2,4⟩]
def r60x3 : List Seed := [⟨39,2,4⟩,⟨8,2,4⟩,⟨40,2,4⟩,⟨9,4,8⟩]
def r60x4 : List Seed := [⟨41,4,8⟩,⟨10,3,6⟩,⟨42,3,6⟩,⟨11,3,6⟩]
def r60x5 : List Seed := [⟨43,3,6⟩,⟨12,3,6⟩,⟨44,3,6⟩,⟨13,1,2⟩]
def r60x6 : List Seed := [⟨45,1,2⟩,⟨14,1,2⟩,⟨46,1,2⟩,⟨15,1,2⟩]
def r60x7 : List Seed := [⟨47,1,2⟩,⟨16,1,2⟩,⟨48,1,2⟩,⟨17,2,4⟩]
def r60x8 : List Seed := [⟨49,2,4⟩,⟨18,4,8⟩,⟨50,7,14⟩,⟨818,7,14⟩]
def r60x9 : List Seed := [⟨19,3,6⟩,⟨51,3,6⟩,⟨20,3,6⟩,⟨52,3,6⟩]
def r60x10 : List Seed := [⟨21,2,4⟩,⟨53,2,4⟩,⟨22,2,4⟩,⟨54,2,4⟩]
def r60x11 : List Seed := [⟨23,2,4⟩,⟨55,2,4⟩,⟨24,2,4⟩,⟨56,2,4⟩]
def r60x12 : List Seed := [⟨25,5,10⟩,⟨57,6,12⟩,⟨121,6,12⟩,⟨26,3,6⟩]
def r60x13 : List Seed := [⟨58,3,6⟩,⟨27,3,6⟩,⟨59,3,6⟩,⟨28,3,6⟩]
def r60x14 : List Seed := [⟨60,3,6⟩,⟨29,0,0⟩,⟨30,0,0⟩,⟨31,0,0⟩]

theorem table60 : seeds 60 32=r60x0 ++ r60x1 ++ r60x2 ++ r60x3 ++ r60x4 ++ r60x5 ++ r60x6 ++ r60x7 ++ r60x8 ++ r60x9 ++ r60x10 ++ r60x11 ++ r60x12 ++ r60x13 ++ r60x14 := by decide +kernel

theorem ok60x0 : r60x0.all (line 60)=true := by decide +kernel
theorem ok60x1 : r60x1.all (line 60)=true := by decide +kernel
theorem ok60x2 : r60x2.all (line 60)=true := by decide +kernel
theorem ok60x3 : r60x3.all (line 60)=true := by decide +kernel
theorem ok60x4 : r60x4.all (line 60)=true := by decide +kernel
theorem ok60x5 : r60x5.all (line 60)=true := by decide +kernel
theorem ok60x6 : r60x6.all (line 60)=true := by decide +kernel
theorem ok60x7 : r60x7.all (line 60)=true := by decide +kernel
theorem ok60x8 : r60x8.all (line 60)=true := by decide +kernel
theorem ok60x9 : r60x9.all (line 60)=true := by decide +kernel
theorem ok60x10 : r60x10.all (line 60)=true := by decide +kernel
theorem ok60x11 : r60x11.all (line 60)=true := by decide +kernel
theorem ok60x12 : r60x12.all (line 60)=true := by decide +kernel
theorem ok60x13 : r60x13.all (line 60)=true := by decide +kernel
theorem ok60x14 : r60x14.all (line 60)=true := by decide +kernel

theorem checked60 : Panel 60 := by
  refine ⟨by decide +kernel,?_⟩
  simp only [page,table60,List.all_append,ok60x0,ok60x1,ok60x2,ok60x3,ok60x4,ok60x5,ok60x6,ok60x7,ok60x8,ok60x9,ok60x10,ok60x11,ok60x12,ok60x13,ok60x14,Bool.and_true]

end Window.Shorter
