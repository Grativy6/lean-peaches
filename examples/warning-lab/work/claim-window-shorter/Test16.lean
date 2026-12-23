import FirstPages
namespace Window.Shorter
open Window.Rung
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 65000

def r16x0 : List Seed := [⟨0,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨3,0,0⟩]
def r16x1 : List Seed := [⟨4,0,0⟩,⟨5,0,0⟩,⟨6,0,0⟩,⟨7,0,0⟩]
def r16x2 : List Seed := [⟨8,0,0⟩,⟨9,0,0⟩,⟨10,0,0⟩,⟨11,0,0⟩]
def r16x3 : List Seed := [⟨12,0,0⟩,⟨13,0,0⟩,⟨14,0,0⟩,⟨15,0,0⟩]

theorem table16 : seeds 16 32=r16x0 ++ r16x1 ++ r16x2 ++ r16x3 := by decide +kernel

theorem ok16x0 : r16x0.all (line 16)=true := by decide +kernel
theorem ok16x1 : r16x1.all (line 16)=true := by decide +kernel
theorem ok16x2 : r16x2.all (line 16)=true := by decide +kernel
theorem ok16x3 : r16x3.all (line 16)=true := by decide +kernel

theorem checked16 : Panel 16 := by
  refine ⟨by decide +kernel,?_⟩
  simp only [page,table16,List.all_append,ok16x0,ok16x1,ok16x2,ok16x3,Bool.and_true]

end Window.Shorter
