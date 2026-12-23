import FirstPages
namespace Window.Shorter
open Window.Rung
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 65000

def r20x0 : List Seed := [⟨0,0,0⟩,⟨17,1,2⟩,⟨18,5,10⟩,⟨146,5,10⟩]
def r20x1 : List Seed := [⟨35,2,4⟩,⟨19,2,4⟩,⟨4,2,4⟩,⟨20,2,4⟩]
def r20x2 : List Seed := [⟨5,0,0⟩,⟨6,0,0⟩,⟨7,0,0⟩,⟨8,0,0⟩]
def r20x3 : List Seed := [⟨9,3,6⟩,⟨41,3,6⟩,⟨10,1,2⟩,⟨11,1,2⟩]
def r20x4 : List Seed := [⟨12,1,2⟩,⟨13,0,0⟩,⟨14,0,0⟩,⟨15,0,0⟩]

theorem table20 : seeds 20 32=r20x0 ++ r20x1 ++ r20x2 ++ r20x3 ++ r20x4 := by decide +kernel

theorem ok20x0 : r20x0.all (line 20)=true := by decide +kernel
theorem ok20x1 : r20x1.all (line 20)=true := by decide +kernel
theorem ok20x2 : r20x2.all (line 20)=true := by decide +kernel
theorem ok20x3 : r20x3.all (line 20)=true := by decide +kernel
theorem ok20x4 : r20x4.all (line 20)=true := by decide +kernel

theorem checked20 : Panel 20 := by
  refine ⟨by decide +kernel,?_⟩
  simp only [page,table20,List.all_append,ok20x0,ok20x1,ok20x2,ok20x3,ok20x4,Bool.and_true]

end Window.Shorter
