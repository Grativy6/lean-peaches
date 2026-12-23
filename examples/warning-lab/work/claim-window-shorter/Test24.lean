import FirstPages
namespace Window.Shorter
open Window.Rung
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 65000

def r24x0 : List Seed := [⟨0,0,0⟩,⟨17,2,4⟩,⟨49,2,4⟩,⟨2,1,2⟩]
def r24x1 : List Seed := [⟨18,1,2⟩,⟨3,1,2⟩,⟨19,1,2⟩,⟨4,1,2⟩]
def r24x2 : List Seed := [⟨20,1,2⟩,⟨5,1,2⟩,⟨21,1,2⟩,⟨6,1,2⟩]
def r24x3 : List Seed := [⟨22,1,2⟩,⟨7,1,2⟩,⟨23,1,2⟩,⟨8,1,2⟩]
def r24x4 : List Seed := [⟨24,1,2⟩,⟨9,0,0⟩,⟨10,0,0⟩,⟨11,0,0⟩]
def r24x5 : List Seed := [⟨12,0,0⟩,⟨13,0,0⟩,⟨14,0,0⟩,⟨15,0,0⟩]

theorem table24 : seeds 24 32=r24x0 ++ r24x1 ++ r24x2 ++ r24x3 ++ r24x4 ++ r24x5 := by decide +kernel

theorem ok24x0 : r24x0.all (line 24)=true := by decide +kernel
theorem ok24x1 : r24x1.all (line 24)=true := by decide +kernel
theorem ok24x2 : r24x2.all (line 24)=true := by decide +kernel
theorem ok24x3 : r24x3.all (line 24)=true := by decide +kernel
theorem ok24x4 : r24x4.all (line 24)=true := by decide +kernel
theorem ok24x5 : r24x5.all (line 24)=true := by decide +kernel

theorem checked24 : Panel 24 := by
  refine ⟨by decide +kernel,?_⟩
  simp only [page,table24,List.all_append,ok24x0,ok24x1,ok24x2,ok24x3,ok24x4,ok24x5,Bool.and_true]

end Window.Shorter
