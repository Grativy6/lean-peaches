import FirstPages
namespace Window.Shorter
open Window.Rung
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 65000

def r22x0 : List Seed := [⟨0,0,0⟩,⟨17,1,2⟩,⟨18,2,4⟩,⟨35,2,4⟩]
def r22x1 : List Seed := [⟨19,2,4⟩,⟨4,2,4⟩,⟨20,2,4⟩,⟨37,4,8⟩]
def r22x2 : List Seed := [⟨21,4,8⟩,⟨6,3,6⟩,⟨22,3,6⟩,⟨7,0,0⟩]
def r22x3 : List Seed := [⟨8,0,0⟩,⟨9,1,2⟩,⟨10,4,8⟩,⟨170,4,8⟩]
def r22x4 : List Seed := [⟨11,1,2⟩,⟨12,1,2⟩,⟨13,5,10⟩,⟨45,5,10⟩]
def r22x5 : List Seed := [⟨14,2,4⟩,⟨15,0,0⟩]

theorem table22 : seeds 22 32=r22x0 ++ r22x1 ++ r22x2 ++ r22x3 ++ r22x4 ++ r22x5 := by decide +kernel

theorem ok22x0 : r22x0.all (line 22)=true := by decide +kernel
theorem ok22x1 : r22x1.all (line 22)=true := by decide +kernel
theorem ok22x2 : r22x2.all (line 22)=true := by decide +kernel
theorem ok22x3 : r22x3.all (line 22)=true := by decide +kernel
theorem ok22x4 : r22x4.all (line 22)=true := by decide +kernel
theorem ok22x5 : r22x5.all (line 22)=true := by decide +kernel

theorem checked22 : Panel 22 := by
  refine ⟨by decide +kernel,?_⟩
  simp only [page,table22,List.all_append,ok22x0,ok22x1,ok22x2,ok22x3,ok22x4,ok22x5,Bool.and_true]

end Window.Shorter
