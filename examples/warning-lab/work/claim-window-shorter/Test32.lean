import FirstPages
namespace Window.Shorter
open Window.Rung
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 65000

def r32x0 : List Seed := [⟨0,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨3,0,0⟩]
def r32x1 : List Seed := [⟨4,0,0⟩,⟨5,0,0⟩,⟨6,0,0⟩,⟨7,0,0⟩]
def r32x2 : List Seed := [⟨8,0,0⟩,⟨9,0,0⟩,⟨10,0,0⟩,⟨11,0,0⟩]
def r32x3 : List Seed := [⟨12,0,0⟩,⟨13,0,0⟩,⟨14,0,0⟩,⟨15,0,0⟩]
def r32x4 : List Seed := [⟨16,0,0⟩,⟨17,0,0⟩,⟨18,0,0⟩,⟨19,0,0⟩]
def r32x5 : List Seed := [⟨20,0,0⟩,⟨21,0,0⟩,⟨22,0,0⟩,⟨23,0,0⟩]
def r32x6 : List Seed := [⟨24,0,0⟩,⟨25,0,0⟩,⟨26,0,0⟩,⟨27,0,0⟩]
def r32x7 : List Seed := [⟨28,0,0⟩,⟨29,0,0⟩,⟨30,0,0⟩,⟨31,0,0⟩]

theorem table32 : seeds 32 32=r32x0 ++ r32x1 ++ r32x2 ++ r32x3 ++ r32x4 ++ r32x5 ++ r32x6 ++ r32x7 := by decide +kernel

theorem ok32x0 : r32x0.all (line 32)=true := by decide +kernel
theorem ok32x1 : r32x1.all (line 32)=true := by decide +kernel
theorem ok32x2 : r32x2.all (line 32)=true := by decide +kernel
theorem ok32x3 : r32x3.all (line 32)=true := by decide +kernel
theorem ok32x4 : r32x4.all (line 32)=true := by decide +kernel
theorem ok32x5 : r32x5.all (line 32)=true := by decide +kernel
theorem ok32x6 : r32x6.all (line 32)=true := by decide +kernel
theorem ok32x7 : r32x7.all (line 32)=true := by decide +kernel

theorem checked32 : Panel 32 := by
  refine ⟨by decide +kernel,?_⟩
  simp only [page,table32,List.all_append,ok32x0,ok32x1,ok32x2,ok32x3,ok32x4,ok32x5,ok32x6,ok32x7,Bool.and_true]

end Window.Shorter
