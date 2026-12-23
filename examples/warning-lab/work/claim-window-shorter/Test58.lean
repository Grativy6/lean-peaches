import FirstPages
namespace Window.Shorter
open Window.Rung
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 65000

def r58x0 : List Seed := [⟨0,0,0⟩,⟨33,1,2⟩,⟨34,2,4⟩,⟨67,2,4⟩]
def r58x1 : List Seed := [⟨35,2,4⟩,⟨4,2,4⟩,⟨36,2,4⟩,⟨37,7,14⟩]
def r58x2 : List Seed := [⟨1445,7,14⟩,⟨6,3,6⟩,⟨38,3,6⟩,⟨7,2,4⟩]
def r58x3 : List Seed := [⟨39,2,4⟩,⟨8,2,4⟩,⟨40,2,4⟩,⟨9,3,6⟩]
def r58x4 : List Seed := [⟨41,3,6⟩,⟨10,5,10⟩,⟨42,5,10⟩,⟨11,1,2⟩]
def r58x5 : List Seed := [⟨43,1,2⟩,⟨12,1,2⟩,⟨44,1,2⟩,⟨13,3,6⟩]
def r58x6 : List Seed := [⟨45,3,6⟩,⟨14,2,4⟩,⟨46,2,4⟩,⟨15,1,2⟩]
def r58x7 : List Seed := [⟨47,1,2⟩,⟨16,1,2⟩,⟨48,1,2⟩,⟨17,2,4⟩]
def r58x8 : List Seed := [⟨49,2,4⟩,⟨18,3,6⟩,⟨50,3,6⟩,⟨19,2,4⟩]
def r58x9 : List Seed := [⟨51,2,4⟩,⟨20,2,4⟩,⟨52,2,4⟩,⟨21,6,12⟩]
def r58x10 : List Seed := [⟨53,7,14⟩,⟨117,7,14⟩,⟨22,3,6⟩,⟨54,3,6⟩]
def r58x11 : List Seed := [⟨23,2,4⟩,⟨55,2,4⟩,⟨24,2,4⟩,⟨56,2,4⟩]
def r58x12 : List Seed := [⟨25,3,6⟩,⟨57,3,6⟩,⟨26,6,12⟩,⟨58,8,16⟩]
def r58x13 : List Seed := [⟨7354,8,16⟩,⟨27,0,0⟩,⟨28,0,0⟩,⟨29,2,4⟩]
def r58x14 : List Seed := [⟨30,1,2⟩,⟨31,0,0⟩]

theorem table58 : seeds 58 32=r58x0 ++ r58x1 ++ r58x2 ++ r58x3 ++ r58x4 ++ r58x5 ++ r58x6 ++ r58x7 ++ r58x8 ++ r58x9 ++ r58x10 ++ r58x11 ++ r58x12 ++ r58x13 ++ r58x14 := by decide +kernel

theorem ok58x0 : r58x0.all (line 58)=true := by decide +kernel
theorem ok58x1 : r58x1.all (line 58)=true := by decide +kernel
theorem ok58x2 : r58x2.all (line 58)=true := by decide +kernel
theorem ok58x3 : r58x3.all (line 58)=true := by decide +kernel
theorem ok58x4 : r58x4.all (line 58)=true := by decide +kernel
theorem ok58x5 : r58x5.all (line 58)=true := by decide +kernel
theorem ok58x6 : r58x6.all (line 58)=true := by decide +kernel
theorem ok58x7 : r58x7.all (line 58)=true := by decide +kernel
theorem ok58x8 : r58x8.all (line 58)=true := by decide +kernel
theorem ok58x9 : r58x9.all (line 58)=true := by decide +kernel
theorem ok58x10 : r58x10.all (line 58)=true := by decide +kernel
theorem ok58x11 : r58x11.all (line 58)=true := by decide +kernel
theorem ok58x12 : r58x12.all (line 58)=true := by decide +kernel
theorem ok58x13 : r58x13.all (line 58)=true := by decide +kernel
theorem ok58x14 : r58x14.all (line 58)=true := by decide +kernel

theorem checked58 : Panel 58 := by
  refine ⟨by decide +kernel,?_⟩
  simp only [page,table58,List.all_append,ok58x0,ok58x1,ok58x2,ok58x3,ok58x4,ok58x5,ok58x6,ok58x7,ok58x8,ok58x9,ok58x10,ok58x11,ok58x12,ok58x13,ok58x14,Bool.and_true]

end Window.Shorter
