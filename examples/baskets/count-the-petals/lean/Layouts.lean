import Std
namespace Layouts
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000



def winners : List Nat := [
  1547, 659, 1171, 1299, 1555, 1187, 1315, 1571, 707,
  1219, 1347, 1603, 1667, 653, 1165, 1293, 1549, 1109,
  405, 661, 1173, 789, 1301, 1557, 677, 1189, 1317,
  1573, 709, 1221, 1349, 1605, 1669, 1561, 1577, 1225,
  1353, 1609, 1617, 662, 1174, 1302, 1558, 1190, 1318,
  1574, 710, 1222, 1350, 1606, 1226, 1610]

def maximal : List Nat := [
  903, 1415, 1799, 1419, 1929, 1087, 1135, 1147, 939,
  1465, 1521, 1969, 2017, 1150, 942, 1934, 1402, 255,
  383, 639, 495, 879, 507, 891, 1017, 510, 894,
  1018, 1978, 2034, 2044]

def privateRows : List Nat := [
  647, 1159, 1543, 1163, 1673, 1047, 1095, 1107, 651,
  1177, 1233, 1585, 1633, 1110, 678, 1166, 1354, 151,
  279, 535, 397, 781, 403, 787, 665, 406, 790,
  714, 1178, 1234, 668]

def subset (s m : Nat) := (s &&& m) == s

def weight (m : Nat) : Nat :=
  (subset 1 m).toNat +
  (subset 2 m).toNat +
  (subset 4 m).toNat +
  (subset 8 m).toNat +
  (subset 16 m).toNat +
  (subset 32 m).toNat +
  (subset 64 m).toNat +
  (subset 128 m).toNat +
  (subset 256 m).toNat +
  (subset 512 m).toNat +
  (subset 1024 m).toNat

def containsWinner (m : Nat) := winners.any (fun s => subset s m)
def covered (m : Nat) := maximal.any (fun s => subset m s)
def five (m : Nat) := weight m == 5
def grid := List.range 2048
def designs := grid.filter five
def valid (m : Nat) :=
  (containsWinner m || covered m) && (!(containsWinner m && covered m)) &&
    (!five m || (containsWinner m == winners.contains m))

theorem lattice_law : grid.all valid = true := by decide +kernel

theorem totals_law : designs.length = 462 ∧ (designs.filter containsWinner).length = 52 ∧
    (designs.filter covered).length = 410 := by decide +kernel

theorem trans_law {a b c : Nat} (h : subset a b=true) (g : subset b c=true) : subset a c=true := by
  unfold subset at *
  have p := beq_iff_eq.mp h
  have q := beq_iff_eq.mp g
  apply beq_iff_eq.mpr
  calc
    a &&& c = (a &&& b) &&& c := congrArg (fun s => s &&& c) p.symm
    _ = a := by rw [Nat.and_assoc,q,p]

theorem bit_law (a b i : Nat) (s : subset a b=true) (h : a.testBit i=true) :
    b.testBit i=true := by
  unfold subset at s
  have f := congrArg (fun t => Nat.testBit t i) (beq_iff_eq.mp s)
  simp only [Nat.testBit_and,h,Bool.true_and] at f
  exact f

theorem distinct_law : designs.Nodup := List.Pairwise.filter five List.nodup_range

theorem grid_law (m : Nat) : m ∈ grid ↔ m < 2048 := List.mem_range

theorem sample_law (m : Nat) : m∈designs ↔ m<2048 ∧ weight m=5 := by
  simp [designs,grid,five]

theorem tested_law (m : Nat) (h : m < 2048) : valid m=true :=
  List.all_eq_true.mp lattice_law m (List.mem_range.mpr h)

theorem fifth_law (m : Nat) (h : m < 2048) (k : weight m=5) :
    containsWinner m=true ↔ m∈winners := by
  have g := tested_law m h
  have t : five m=true := beq_iff_eq.mpr k
  unfold valid at g
  simp only [Bool.and_eq_true,t,Bool.not_true,Bool.false_or,beq_iff_eq] at g
  rw [g.2,List.contains_iff_mem]

theorem partition_law (m : Nat) (h : m < 2048) :
    containsWinner m=true ∨ covered m=true := by
  have a := tested_law m h
  exact Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp a).1).1

theorem frequencies_law :
    (winners.filter (subset 16)).length=17 ∧ (winners.filter (subset 1024)).length=42 := by decide +kernel

def unique : List Nat → Bool
  | [] => true
  | a::xs => !(xs.any (fun b => a == b)) && unique xs

theorem unique_law (xs : List Nat) (h : unique xs=true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    simp only [unique,Bool.and_eq_true] at h
    refine List.nodup_cons.mpr ⟨?_,ih h.2⟩
    intro g
    have t : rest.any (fun b => a == b) = true := List.any_eq_true.mpr ⟨a,g,beq_self_eq_true _⟩
    rw [t] at h
    exact Bool.false_ne_true h.1

theorem table_law : winners.length=52 ∧ winners.Nodup ∧ winners.all (fun m => decide (m<2048) && five m) = true ∧
    maximal.length=31 ∧ maximal.Nodup ∧ privateRows.length=31 ∧ privateRows.Nodup := by decide +kernel

theorem separation_law :
    privateRows.all (fun m => (decide (m<2048) && five m && covered m) &&
      privateRows.all (fun t => (m == t) || containsWinner (m ||| t))) = true := by decide +kernel
end Layouts
