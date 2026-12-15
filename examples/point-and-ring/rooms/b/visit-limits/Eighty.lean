import PriceAfter

/-! Seven actual OneTotal questions in four visits on all 80 splits
of total 158 at cutoff 150. Visit limits are 1,1,3,3. The fourth
visit and the decoding table are exported from the planner's tree.
Check every original split in the kernel, including the message sizes. -/
namespace RingLab.Limited
open RingLab.Later
abbrev Query := ℕ × ℕ
abbrev Ask := Query → Bool

def sender (d : ℕ) : Ask := fun q => decide (value 158 d q.1 q.2 ≤ 150)

def visit3 : Bool → Bool → List Query
  | true, true => [(146,69),(96,73)]
  | true, false => [(136,13),(130,16),(124,19)]
  | false, true => [(84,59),(76,63)]
  | false, false => [(66,48),(60,51),(54,54)]

def visit4 : List Bool → List Query
  | [false,false,false,false,false] => [(52,158),(50,158)]
  | [false,false,false,false,true] => [(58,158),(56,158)]
  | [false,false,false,true,true] => [(64,158),(62,158)]
  | [false,false,true,false,false] => [(46,158),(44,158)]
  | [false,false,true,true,false] => [(40,158),(38,158)]
  | [false,false,true,true,true] => [(68,55),(36,158)]
  | [false,true,false,false] => [(74,57),(72,58),(32,158)]
  | [false,true,false,true] => [(82,158),(80,158),(78,158)]
  | [false,true,true,false] => [(24,158),(22,158),(20,158)]
  | [false,true,true,true] => [(88,64),(86,65),(18,158)]
  | [true,false,false,false,false] => [(122,158),(120,158)]
  | [true,false,false,false,true] => [(128,158),(126,158)]
  | [true,false,false,true,true] => [(134,158),(132,158)]
  | [true,false,true,false,false] => [(116,158),(114,158)]
  | [true,false,true,true,false] => [(110,158),(108,158)]
  | [true,false,true,true,true] => [(138,20),(106,158)]
  | [true,true,false,false] => [(94,67),(92,68),(12,158)]
  | [true,true,false,true] => [(144,22),(142,23),(102,158)]
  | [true,true,true,false] => [(4,158),(2,158),(0,158)]
  | [true,true,true,true] => [(150,74),(148,75),(158,73)]
  | _ => []

def history (ask : Ask) : List Bool × List ℕ :=
  let a := ask (90,66)
  let b := ask (if a then (140,21) else (70,56))
  let c := (visit3 a b).map ask
  let w := a :: b :: c
  let d := (visit4 w).map ask
  (w ++ d, [1,1,c.length,d.length])

def labels : List ℕ :=
  [51, 50, 80, 49, 48, 47, 80, 46, 80, 80, 80, 80, 45, 44, 80, 43,
   54, 53, 80, 52, 80, 80, 80, 80, 57, 56, 80, 55, 58, 42, 59, 41,
   60, 40, 80, 39, 61, 80, 62, 38, 37, 36, 80, 35, 80, 80, 80, 34,
   66, 65, 80, 64, 80, 80, 80, 63, 67, 33, 80, 32, 68, 80, 69, 31,
   16, 15, 80, 14, 13, 12, 80, 11, 80, 80, 80, 80, 10, 9, 80, 8,
   19, 18, 80, 17, 80, 80, 80, 80, 22, 21, 80, 20, 23, 7, 24, 6,
   70, 30, 80, 29, 71, 80, 72, 28, 25, 5, 80, 4, 26, 80, 27, 3,
   76, 75, 80, 74, 80, 80, 80, 73, 2, 77, 1, 80, 80, 78, 0, 79]

def lookup (w : List Bool) :=
  labels[w.foldl (fun x b => 2*x+b.toNat) 0]?.getD 80

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem all_eighty : ∀ d : Fin 80,
    lookup (history (sender d.val)).1 = d.val ∧
    ((history (sender d.val)).2 = [1,1,2,3] ∨
     (history (sender d.val)).2 = [1,1,3,2]) := by decide +kernel

theorem later (d : Fin 80) (u v : ℕ) :
    answer 158 150 (lookup (history (sender d.val)).1) u v ↔
    answer 158 150 d.val u v := by rw [(all_eighty d).1]

theorem distinct {d e : Fin 80} (eq : (history (sender d.val)).1 =
    (history (sender e.val)).1) : d = e := by
  have h := congrArg lookup eq
  rw [(all_eighty d).1,(all_eighty e).1] at h
  exact Fin.ext h

/-- The last two visits, when fixed in advance, have different upper
bounds from the run count. This step assumes the geometric estimates. -/
theorem fixed_sizes {cells pieces total : ℕ}
    (hc : cells ≤ 4) (hp : pieces ≤ 7)
    (cap : total ≤ 16*cells+2*pieces ∨ total ≤ 18*cells+pieces) :
    total ≤ 79 := by omega

/-- One, two and three runs hold at most 19, 20 and 22 positions
respectively. Every position of the 80-case schedule is needed. -/
theorem pattern {one two three total : ℕ}
    (cells : one+two+three ≤ 4) (pieces : one+2*two+3*three ≤ 7)
    (bound : total ≤ 19*one+20*two+22*three) (target : 80 ≤ total) :
    total = 80 ∧ one = 2 ∧ two = 1 ∧ three = 1 := by omega

theorem seven_min {q : ℕ} (capacity : 80 ≤ 2^q) : 7 ≤ q := by
  by_contra! h
  have a := Nat.pow_le_pow_right (by decide : 0 < 2) (show q ≤ 6 by omega)
  omega

theorem threshold : ((288:ℕ)+1)*(21747000*150) ≤ (995499-150*150)^2 ∧
    (995499-150*151)^2 < (288+1)*(21747000*151:ℕ) := by decide

#print axioms all_eighty
#print axioms later
#print axioms distinct
#print axioms fixed_sizes
#print axioms pattern
#print axioms seven_min
#print axioms threshold
end RingLab.Limited
