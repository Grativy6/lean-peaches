import FirstPages
namespace Window.Shorter
open Window.Rung
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 65000

def r34x0 : List Seed := [⟨0,0,0⟩,⟨33,1,2⟩,⟨34,2,4⟩,⟨3,0,0⟩]
def r34x1 : List Seed := [⟨4,0,0⟩,⟨69,4,8⟩,⟨421,4,8⟩,⟨6,1,2⟩]
def r34x2 : List Seed := [⟨7,0,0⟩,⟨8,0,0⟩,⟨9,1,2⟩,⟨10,3,6⟩]
def r34x3 : List Seed := [⟨11,0,0⟩,⟨12,0,0⟩,⟨13,2,4⟩,⟨14,1,2⟩]
def r34x4 : List Seed := [⟨15,0,0⟩,⟨16,0,0⟩,⟨17,1,2⟩,⟨18,2,4⟩]
def r34x5 : List Seed := [⟨19,0,0⟩,⟨20,0,0⟩,⟨21,3,6⟩,⟨22,1,2⟩]
def r34x6 : List Seed := [⟨23,0,0⟩,⟨24,0,0⟩,⟨25,1,2⟩,⟨26,5,10⟩]
def r34x7 : List Seed := [⟨730,5,10⟩,⟨27,0,0⟩,⟨28,0,0⟩,⟨29,2,4⟩]
def r34x8 : List Seed := [⟨30,1,2⟩,⟨31,0,0⟩]

theorem table34 : seeds 34 32=r34x0 ++ r34x1 ++ r34x2 ++ r34x3 ++ r34x4 ++ r34x5 ++ r34x6 ++ r34x7 ++ r34x8 := by decide +kernel

theorem ok34x0 : r34x0.all (line 34)=true := by decide +kernel
theorem ok34x1 : r34x1.all (line 34)=true := by decide +kernel
theorem ok34x2 : r34x2.all (line 34)=true := by decide +kernel
theorem ok34x3 : r34x3.all (line 34)=true := by decide +kernel
theorem ok34x4 : r34x4.all (line 34)=true := by decide +kernel
theorem ok34x5 : r34x5.all (line 34)=true := by decide +kernel
theorem ok34x6 : r34x6.all (line 34)=true := by decide +kernel
theorem ok34x7 : r34x7.all (line 34)=true := by decide +kernel
theorem ok34x8 : r34x8.all (line 34)=true := by decide +kernel

theorem checked34 : Panel 34 := by
  refine ⟨by decide +kernel,?_⟩
  simp only [page,table34,List.all_append,ok34x0,ok34x1,ok34x2,ok34x3,ok34x4,ok34x5,ok34x6,ok34x7,ok34x8,Bool.and_true]

end Window.Shorter
