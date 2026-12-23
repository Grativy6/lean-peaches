import FirstPages
namespace Window.Shorter
open Window.Rung
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 65000

def r54x0 : List Seed := [⟨0,0,0⟩,⟨33,1,2⟩,⟨34,2,4⟩,⟨35,6,12⟩]
def r54x1 : List Seed := [⟨1827,6,12⟩,⟨68,3,6⟩,⟨36,3,6⟩,⟨37,8,16⟩]
def r54x2 : List Seed := [⟨4901,8,16⟩,⟨390,4,8⟩,⟨38,4,8⟩,⟨7,1,2⟩]
def r54x3 : List Seed := [⟨39,1,2⟩,⟨8,1,2⟩,⟨40,1,2⟩,⟨9,2,4⟩]
def r54x4 : List Seed := [⟨41,2,4⟩,⟨10,5,10⟩,⟨42,10,20⟩,⟨9258,10,20⟩]
def r54x5 : List Seed := [⟨11,2,4⟩,⟨43,2,4⟩,⟨12,2,4⟩,⟨44,2,4⟩]
def r54x6 : List Seed := [⟨13,6,12⟩,⟨45,7,14⟩,⟨109,7,14⟩,⟨14,3,6⟩]
def r54x7 : List Seed := [⟨46,3,6⟩,⟨15,1,2⟩,⟨47,1,2⟩,⟨16,1,2⟩]
def r54x8 : List Seed := [⟨48,1,2⟩,⟨17,2,4⟩,⟨49,2,4⟩,⟨18,3,6⟩]
def r54x9 : List Seed := [⟨50,3,6⟩,⟨19,3,6⟩,⟨51,3,6⟩,⟨20,3,6⟩]
def r54x10 : List Seed := [⟨52,3,6⟩,⟨21,5,10⟩,⟨53,5,10⟩,⟨22,4,8⟩]
def r54x11 : List Seed := [⟨54,4,8⟩,⟨23,0,0⟩,⟨24,0,0⟩,⟨25,1,2⟩]
def r54x12 : List Seed := [⟨26,3,6⟩,⟨27,1,2⟩,⟨28,1,2⟩,⟨29,4,8⟩]
def r54x13 : List Seed := [⟨30,2,4⟩,⟨31,0,0⟩]

theorem table54 : seeds 54 32=r54x0 ++ r54x1 ++ r54x2 ++ r54x3 ++ r54x4 ++ r54x5 ++ r54x6 ++ r54x7 ++ r54x8 ++ r54x9 ++ r54x10 ++ r54x11 ++ r54x12 ++ r54x13 := by decide +kernel

theorem ok54x0 : r54x0.all (line 54)=true := by decide +kernel
theorem ok54x1 : r54x1.all (line 54)=true := by decide +kernel
theorem ok54x2 : r54x2.all (line 54)=true := by decide +kernel
theorem ok54x3 : r54x3.all (line 54)=true := by decide +kernel
theorem ok54x4 : r54x4.all (line 54)=true := by decide +kernel
theorem ok54x5 : r54x5.all (line 54)=true := by decide +kernel
theorem ok54x6 : r54x6.all (line 54)=true := by decide +kernel
theorem ok54x7 : r54x7.all (line 54)=true := by decide +kernel
theorem ok54x8 : r54x8.all (line 54)=true := by decide +kernel
theorem ok54x9 : r54x9.all (line 54)=true := by decide +kernel
theorem ok54x10 : r54x10.all (line 54)=true := by decide +kernel
theorem ok54x11 : r54x11.all (line 54)=true := by decide +kernel
theorem ok54x12 : r54x12.all (line 54)=true := by decide +kernel
theorem ok54x13 : r54x13.all (line 54)=true := by decide +kernel

theorem checked54 : Panel 54 := by
  refine ⟨by decide +kernel,?_⟩
  simp only [page,table54,List.all_append,ok54x0,ok54x1,ok54x2,ok54x3,ok54x4,ok54x5,ok54x6,ok54x7,ok54x8,ok54x9,ok54x10,ok54x11,ok54x12,ok54x13,Bool.and_true]

end Window.Shorter
