import FirstPages
namespace Window.Shorter
open Window.Rung
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 65000

def r26x0 : List Seed := [⟨0,0,0⟩,⟨17,1,2⟩,⟨18,2,4⟩,⟨3,1,2⟩]
def r26x1 : List Seed := [⟨19,1,2⟩,⟨4,1,2⟩,⟨20,1,2⟩,⟨165,4,8⟩]
def r26x2 : List Seed := [⟨21,5,10⟩,⟨53,5,10⟩,⟨6,2,4⟩,⟨22,2,4⟩]
def r26x3 : List Seed := [⟨7,1,2⟩,⟨23,1,2⟩,⟨8,1,2⟩,⟨24,1,2⟩]
def r26x4 : List Seed := [⟨9,2,4⟩,⟨25,2,4⟩,⟨10,4,8⟩,⟨26,5,10⟩]
def r26x5 : List Seed := [⟨58,5,10⟩,⟨11,0,0⟩,⟨12,0,0⟩,⟨13,2,4⟩]
def r26x6 : List Seed := [⟨14,1,2⟩,⟨15,0,0⟩]

theorem table26 : seeds 26 32=r26x0 ++ r26x1 ++ r26x2 ++ r26x3 ++ r26x4 ++ r26x5 ++ r26x6 := by decide +kernel

theorem ok26x0 : r26x0.all (line 26)=true := by decide +kernel
theorem ok26x1 : r26x1.all (line 26)=true := by decide +kernel
theorem ok26x2 : r26x2.all (line 26)=true := by decide +kernel
theorem ok26x3 : r26x3.all (line 26)=true := by decide +kernel
theorem ok26x4 : r26x4.all (line 26)=true := by decide +kernel
theorem ok26x5 : r26x5.all (line 26)=true := by decide +kernel
theorem ok26x6 : r26x6.all (line 26)=true := by decide +kernel

theorem checked26 : Panel 26 := by
  refine ⟨by decide +kernel,?_⟩
  simp only [page,table26,List.all_append,ok26x0,ok26x1,ok26x2,ok26x3,ok26x4,ok26x5,ok26x6,Bool.and_true]

end Window.Shorter
