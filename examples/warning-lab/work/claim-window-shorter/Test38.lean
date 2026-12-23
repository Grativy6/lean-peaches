import FirstPages
namespace Window.Shorter
open Window.Rung
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 65000

def r38x0 : List Seed := [⟨0,0,0⟩,⟨33,1,2⟩,⟨34,2,4⟩,⟨35,5,10⟩]
def r38x1 : List Seed := [⟨419,5,10⟩,⟨68,3,6⟩,⟨36,3,6⟩,⟨37,8,16⟩]
def r38x2 : List Seed := [⟨3877,8,16⟩,⟨390,4,8⟩,⟨38,4,8⟩,⟨7,0,0⟩]
def r38x3 : List Seed := [⟨8,0,0⟩,⟨9,1,2⟩,⟨10,4,8⟩,⟨234,4,8⟩]
def r38x4 : List Seed := [⟨11,1,2⟩,⟨12,1,2⟩,⟨13,6,12⟩,⟨77,6,12⟩]
def r38x5 : List Seed := [⟨14,2,4⟩,⟨15,0,0⟩,⟨16,0,0⟩,⟨17,1,2⟩]
def r38x6 : List Seed := [⟨18,2,4⟩,⟨19,2,4⟩,⟨20,2,4⟩,⟨21,4,8⟩]
def r38x7 : List Seed := [⟨22,3,6⟩,⟨23,0,0⟩,⟨24,0,0⟩,⟨25,1,2⟩]
def r38x8 : List Seed := [⟨26,3,6⟩,⟨27,1,2⟩,⟨28,1,2⟩,⟨29,4,8⟩]
def r38x9 : List Seed := [⟨30,2,4⟩,⟨31,0,0⟩]

theorem table38 : seeds 38 32=r38x0 ++ r38x1 ++ r38x2 ++ r38x3 ++ r38x4 ++ r38x5 ++ r38x6 ++ r38x7 ++ r38x8 ++ r38x9 := by decide +kernel

theorem ok38x0 : r38x0.all (line 38)=true := by decide +kernel
theorem ok38x1 : r38x1.all (line 38)=true := by decide +kernel
theorem ok38x2 : r38x2.all (line 38)=true := by decide +kernel
theorem ok38x3 : r38x3.all (line 38)=true := by decide +kernel
theorem ok38x4 : r38x4.all (line 38)=true := by decide +kernel
theorem ok38x5 : r38x5.all (line 38)=true := by decide +kernel
theorem ok38x6 : r38x6.all (line 38)=true := by decide +kernel
theorem ok38x7 : r38x7.all (line 38)=true := by decide +kernel
theorem ok38x8 : r38x8.all (line 38)=true := by decide +kernel
theorem ok38x9 : r38x9.all (line 38)=true := by decide +kernel

theorem checked38 : Panel 38 := by
  refine ⟨by decide +kernel,?_⟩
  simp only [page,table38,List.all_append,ok38x0,ok38x1,ok38x2,ok38x3,ok38x4,ok38x5,ok38x6,ok38x7,ok38x8,ok38x9,Bool.and_true]

end Window.Shorter
