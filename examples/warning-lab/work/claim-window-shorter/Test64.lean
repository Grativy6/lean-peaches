import FirstPages
namespace Window.Shorter
open Window.Rung
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 65000

def r64x0 : List Seed := [⟨0,0,0⟩,⟨1,0,0⟩,⟨2,0,0⟩,⟨3,0,0⟩]
def r64x1 : List Seed := [⟨4,0,0⟩,⟨5,0,0⟩,⟨6,0,0⟩,⟨7,0,0⟩]
def r64x2 : List Seed := [⟨8,0,0⟩,⟨9,0,0⟩,⟨10,0,0⟩,⟨11,0,0⟩]
def r64x3 : List Seed := [⟨12,0,0⟩,⟨13,0,0⟩,⟨14,0,0⟩,⟨15,0,0⟩]
def r64x4 : List Seed := [⟨16,0,0⟩,⟨17,0,0⟩,⟨18,0,0⟩,⟨19,0,0⟩]
def r64x5 : List Seed := [⟨20,0,0⟩,⟨21,0,0⟩,⟨22,0,0⟩,⟨23,0,0⟩]
def r64x6 : List Seed := [⟨24,0,0⟩,⟨25,0,0⟩,⟨26,0,0⟩,⟨27,0,0⟩]
def r64x7 : List Seed := [⟨28,0,0⟩,⟨29,0,0⟩,⟨30,0,0⟩,⟨31,0,0⟩]
def r64x8 : List Seed := [⟨32,0,0⟩,⟨33,0,0⟩,⟨34,0,0⟩,⟨35,0,0⟩]
def r64x9 : List Seed := [⟨36,0,0⟩,⟨37,0,0⟩,⟨38,0,0⟩,⟨39,0,0⟩]
def r64x10 : List Seed := [⟨40,0,0⟩,⟨41,0,0⟩,⟨42,0,0⟩,⟨43,0,0⟩]
def r64x11 : List Seed := [⟨44,0,0⟩,⟨45,0,0⟩,⟨46,0,0⟩,⟨47,0,0⟩]
def r64x12 : List Seed := [⟨48,0,0⟩,⟨49,0,0⟩,⟨50,0,0⟩,⟨51,0,0⟩]
def r64x13 : List Seed := [⟨52,0,0⟩,⟨53,0,0⟩,⟨54,0,0⟩,⟨55,0,0⟩]
def r64x14 : List Seed := [⟨56,0,0⟩,⟨57,0,0⟩,⟨58,0,0⟩,⟨59,0,0⟩]
def r64x15 : List Seed := [⟨60,0,0⟩,⟨61,0,0⟩,⟨62,0,0⟩,⟨63,0,0⟩]

theorem table64 : seeds 64 32=r64x0 ++ r64x1 ++ r64x2 ++ r64x3 ++ r64x4 ++ r64x5 ++ r64x6 ++ r64x7 ++ r64x8 ++ r64x9 ++ r64x10 ++ r64x11 ++ r64x12 ++ r64x13 ++ r64x14 ++ r64x15 := by decide +kernel

theorem ok64x0 : r64x0.all (line 64)=true := by decide +kernel
theorem ok64x1 : r64x1.all (line 64)=true := by decide +kernel
theorem ok64x2 : r64x2.all (line 64)=true := by decide +kernel
theorem ok64x3 : r64x3.all (line 64)=true := by decide +kernel
theorem ok64x4 : r64x4.all (line 64)=true := by decide +kernel
theorem ok64x5 : r64x5.all (line 64)=true := by decide +kernel
theorem ok64x6 : r64x6.all (line 64)=true := by decide +kernel
theorem ok64x7 : r64x7.all (line 64)=true := by decide +kernel
theorem ok64x8 : r64x8.all (line 64)=true := by decide +kernel
theorem ok64x9 : r64x9.all (line 64)=true := by decide +kernel
theorem ok64x10 : r64x10.all (line 64)=true := by decide +kernel
theorem ok64x11 : r64x11.all (line 64)=true := by decide +kernel
theorem ok64x12 : r64x12.all (line 64)=true := by decide +kernel
theorem ok64x13 : r64x13.all (line 64)=true := by decide +kernel
theorem ok64x14 : r64x14.all (line 64)=true := by decide +kernel
theorem ok64x15 : r64x15.all (line 64)=true := by decide +kernel

theorem checked64 : Panel 64 := by
  refine ⟨by decide +kernel,?_⟩
  simp only [page,table64,List.all_append,ok64x0,ok64x1,ok64x2,ok64x3,ok64x4,ok64x5,ok64x6,ok64x7,ok64x8,ok64x9,ok64x10,ok64x11,ok64x12,ok64x13,ok64x14,ok64x15,Bool.and_true]

end Window.Shorter
