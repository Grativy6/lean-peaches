import TwoChoices
noncomputable section
namespace Window.Signs
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}

open Window.Warning.Lift

/-- All preimages of the proposed ten-bit word in the table of endings. -/
def readBack : ℕ → List ℕ
  | 104 => [0]
  | 102 => [1]
  | 534 => [2]
  | 307 => [3]
  | 523 => [4]
  | 921 => [5]
  | 293 => [6]
  | 204 => [7,15]
  | 146 => [8]
  | 614 => [9]
  | 841 => [10]
  | 819 => [11]
  | 932 => [12]
  | 409 => [13]
  | 208 => [14]
  | _ => []

theorem listed : ∀ s : Fin 16, s.val∈readBack (bright s) := by decide +kernel

def rowOK (s r c d : ℕ) :=
  (rest c d == 1 ||
     (s == 1 && c == 1 && d == 2 && r == 1) ||
     (s == 6 && c == 6 && d == 7 && rest c d == 31) ||
     (s == 9 && c == 9 && d == 10 && rest c d == 17) ||
     (s == 11 && c == 11 && d == 12 && rest c d == 31) ||
     (s == 14 && c == 14 && d == 15 && rest c d == 8191) ||
     (s == 15 && c == 15 && d == 16 && rest c d == 5461) ||
     (s == 13 && c == 77 && d == 2 && rest c d == 19))

def passes (s r c d : ℕ) :=
  if c∣720720 ∧ d∣1680 ∧ c.gcd d=1 then rowOK s r c d else true

def check (r : ℕ) := (readBack (shadow r)).all fun s =>
  (choices s r).all fun c => (choices (s+1) (r+1)).all fun d => passes s r c d

def group (u v : ℕ) := (List.range v).all fun i => check (u+i)

theorem group_spec (h : group i j=true) (lo : i≤r) (hi : r < i+j) : check r=true := by
  have f := (List.all_eq_true.mp h) (r-i) (List.mem_range.mpr (by omega))
  simpa [Nat.add_sub_of_le lo] using f

end Window.Signs
