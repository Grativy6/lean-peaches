import FirstPages
namespace Window.Shorter
open Window.Rung
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 65000

def r30x0 : List Seed := [⟨0,0,0⟩,⟨17,1,2⟩,⟨18,2,4⟩,⟨35,2,4⟩]
def r30x1 : List Seed := [⟨19,2,4⟩,⟨4,2,4⟩,⟨20,2,4⟩,⟨37,4,8⟩]
def r30x2 : List Seed := [⟨21,4,8⟩,⟨6,3,6⟩,⟨22,3,6⟩,⟨7,1,2⟩]
def r30x3 : List Seed := [⟨23,1,2⟩,⟨8,1,2⟩,⟨24,1,2⟩,⟨9,2,4⟩]
def r30x4 : List Seed := [⟨25,2,4⟩,⟨778,6,12⟩,⟨586,6,12⟩,⟨26,4,8⟩]
def r30x5 : List Seed := [⟨11,2,4⟩,⟨27,2,4⟩,⟨12,2,4⟩,⟨28,2,4⟩]
def r30x6 : List Seed := [⟨13,5,10⟩,⟨29,6,12⟩,⟨61,6,12⟩,⟨14,3,6⟩]
def r30x7 : List Seed := [⟨30,3,6⟩,⟨15,0,0⟩]

theorem table30 : seeds 30 32=r30x0 ++ r30x1 ++ r30x2 ++ r30x3 ++ r30x4 ++ r30x5 ++ r30x6 ++ r30x7 := by decide +kernel

theorem ok30x0 : r30x0.all (line 30)=true := by decide +kernel
theorem ok30x1 : r30x1.all (line 30)=true := by decide +kernel
theorem ok30x2 : r30x2.all (line 30)=true := by decide +kernel
theorem ok30x3 : r30x3.all (line 30)=true := by decide +kernel
theorem ok30x4 : r30x4.all (line 30)=true := by decide +kernel
theorem ok30x5 : r30x5.all (line 30)=true := by decide +kernel
theorem ok30x6 : r30x6.all (line 30)=true := by decide +kernel
theorem ok30x7 : r30x7.all (line 30)=true := by decide +kernel

theorem checked30 : Panel 30 := by
  refine ⟨by decide +kernel,?_⟩
  simp only [page,table30,List.all_append,ok30x0,ok30x1,ok30x2,ok30x3,ok30x4,ok30x5,ok30x6,ok30x7,Bool.and_true]

end Window.Shorter
