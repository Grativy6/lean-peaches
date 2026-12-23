import HighGate
import ShortList
import Certified
namespace Window.Roots
open Window.Rung Window.Samples Window.Census Window.Warning
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 150000

theorem census46 : forest 46 16 0 = some 1224 := by decide +kernel

theorem count46 : Certificate 46 16 44 := by decide +kernel

def rows0 : List Seed :=
  [⟨0,0,0⟩,⟨33,1,2⟩,⟨34,2,4⟩,⟨35,4,8⟩,⟨355,4,8⟩,⟨196,3,6⟩,⟨36,3,6⟩,⟨37,8,16⟩,⟨805,8,16⟩,⟨134,4,8⟩,⟨38,4,8⟩]

def rows1 : List Seed :=
  [⟨7,2,4⟩,⟨39,2,4⟩,⟨8,2,4⟩,⟨40,2,4⟩,⟨9,3,6⟩,⟨41,3,6⟩,⟨42,6,12⟩,⟨11,3,6⟩,⟨43,3,6⟩,⟨12,3,6⟩,⟨44,3,6⟩]

def rows2 : List Seed :=
  [⟨13,6,12⟩,⟨45,6,12⟩,⟨14,4,8⟩,⟨46,4,8⟩,⟨15,0,0⟩,⟨16,0,0⟩,⟨17,1,2⟩,⟨18,2,4⟩,⟨19,2,4⟩,⟨20,2,4⟩,⟨21,4,8⟩]

def rows3 : List Seed :=
  [⟨22,3,6⟩,⟨23,1,2⟩,⟨24,1,2⟩,⟨25,2,4⟩,⟨26,4,8⟩,⟨27,2,4⟩,⟨28,2,4⟩,⟨29,7,14⟩,⟨93,7,14⟩,⟨30,3,6⟩,⟨31,0,0⟩]

theorem entries46 : seeds 46 16 = rows0 ++ rows1 ++ rows2 ++ rows3 := by decide +kernel

def allowed (n : ℕ) : Bool := n≤46 || n==93 || !(gate 46 17 n)

def pass (s : Seed) : Bool :=
  (List.range 17).all (fun j => allowed (lift 46 s j).r)

end Window.Roots
