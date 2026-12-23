import FirstPages
namespace Window.Shorter
open Window.Rung
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 65000

def r28x0 : List Seed := [⟨0,0,0⟩,⟨17,1,2⟩,⟨18,3,6⟩,⟨50,3,6⟩]
def r28x1 : List Seed := [⟨35,2,4⟩,⟨19,2,4⟩,⟨4,2,4⟩,⟨20,2,4⟩]
def r28x2 : List Seed := [⟨5,1,2⟩,⟨21,1,2⟩,⟨6,1,2⟩,⟨22,1,2⟩]
def r28x3 : List Seed := [⟨7,1,2⟩,⟨23,1,2⟩,⟨8,1,2⟩,⟨24,1,2⟩]
def r28x4 : List Seed := [⟨9,3,6⟩,⟨25,4,8⟩,⟨57,4,8⟩,⟨10,2,4⟩]
def r28x5 : List Seed := [⟨26,2,4⟩,⟨11,2,4⟩,⟨27,2,4⟩,⟨12,2,4⟩]
def r28x6 : List Seed := [⟨28,2,4⟩,⟨13,0,0⟩,⟨14,0,0⟩,⟨15,0,0⟩]

theorem table28 : seeds 28 32=r28x0 ++ r28x1 ++ r28x2 ++ r28x3 ++ r28x4 ++ r28x5 ++ r28x6 := by decide +kernel

theorem ok28x0 : r28x0.all (line 28)=true := by decide +kernel
theorem ok28x1 : r28x1.all (line 28)=true := by decide +kernel
theorem ok28x2 : r28x2.all (line 28)=true := by decide +kernel
theorem ok28x3 : r28x3.all (line 28)=true := by decide +kernel
theorem ok28x4 : r28x4.all (line 28)=true := by decide +kernel
theorem ok28x5 : r28x5.all (line 28)=true := by decide +kernel
theorem ok28x6 : r28x6.all (line 28)=true := by decide +kernel

theorem checked28 : Panel 28 := by
  refine ⟨by decide +kernel,?_⟩
  simp only [page,table28,List.all_append,ok28x0,ok28x1,ok28x2,ok28x3,ok28x4,ok28x5,ok28x6,Bool.and_true]

end Window.Shorter
