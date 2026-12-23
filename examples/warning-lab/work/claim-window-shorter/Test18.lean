import FirstPages
namespace Window.Shorter
open Window.Rung
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 65000

def r18x0 : List Seed := [⟨0,0,0⟩,⟨17,1,2⟩,⟨18,2,4⟩,⟨3,0,0⟩]
def r18x1 : List Seed := [⟨4,0,0⟩,⟨37,6,12⟩,⟨933,6,12⟩,⟨6,1,2⟩]
def r18x2 : List Seed := [⟨7,0,0⟩,⟨8,0,0⟩,⟨9,1,2⟩,⟨10,3,6⟩]
def r18x3 : List Seed := [⟨26,3,6⟩,⟨11,0,0⟩,⟨12,0,0⟩,⟨13,2,4⟩]
def r18x4 : List Seed := [⟨14,1,2⟩,⟨15,0,0⟩]

theorem table18 : seeds 18 32=r18x0 ++ r18x1 ++ r18x2 ++ r18x3 ++ r18x4 := by decide +kernel

theorem ok18x0 : r18x0.all (line 18)=true := by decide +kernel
theorem ok18x1 : r18x1.all (line 18)=true := by decide +kernel
theorem ok18x2 : r18x2.all (line 18)=true := by decide +kernel
theorem ok18x3 : r18x3.all (line 18)=true := by decide +kernel
theorem ok18x4 : r18x4.all (line 18)=true := by decide +kernel

theorem checked18 : Panel 18 := by
  refine ⟨by decide +kernel,?_⟩
  simp only [page,table18,List.all_append,ok18x0,ok18x1,ok18x2,ok18x3,ok18x4,Bool.and_true]

end Window.Shorter
