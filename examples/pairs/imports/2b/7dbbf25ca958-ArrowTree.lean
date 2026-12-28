import ArrowMenus

namespace Detect
open Twelve

inductive Tree where
  | stop
  | ask (q : ℕ) (yes no : Tree)
open Detect.Tree

-- The yes branch means this particular corner is absent.
def yes (q : ℕ) (xs : List ℕ) := xs.filter (fun i => q.testBit i)
def no (q : ℕ) (xs : List ℕ) := xs.filter (fun i => !q.testBit i)

def solves (palette : List ℕ) : Tree → List ℕ → Bool
  | stop, xs => decide (xs.length ≤ 1)
  | ask q l r, xs =>
    palette.contains q && solves palette l (yes q xs) && solves palette r (no q xs)

def depth : Tree → ℕ
  | stop => 0
  | ask _ l r => max (depth l) (depth r) + 1

def bill : Tree → List ℕ → ℕ
  | stop, _ => 0
  | ask q l r, xs => xs.length + bill l (yes q xs) + bill r (no q xs)

def guide : Tree :=
  (ask 2405 (ask 2747
    (ask 2375 (ask 31 stop stop) stop) (ask 1424 stop (ask 31 stop stop))) 
    (ask 1424 (ask 2747 (ask 31 stop stop) stop) (ask 31 (ask 2375 stop stop) (ask 2747 stop stop))))

theorem visit : solves Twelve.all guide (List.range 13) = true ∧
    solves tests guide (List.range 13) = true ∧
    depth guide = 4 ∧ bill guide (List.range 13) = 49 := by decide +kernel

theorem balance (q : ℕ) (xs : List ℕ) :
    (yes q xs).length + (no q xs).length = xs.length := by
  unfold yes no
  induction xs with
  | nil => rfl
  | cons i is ih =>
    cases e : q.testBit i <;> simp [e] <;> omega

-- Two bounds for any palette and any list of candidates.
theorem capacity {p : List ℕ} {t : Tree} {xs : List ℕ} (s : solves p t xs = true) :
    xs.length ≤ 2^depth t := by
  induction t generalizing xs with
  | stop => simpa [solves,depth] using s
  | ask q l r L R =>
    simp only [solves,Bool.and_eq_true] at s
    rw [depth,pow_succ,←balance q xs]
    have a := Nat.pow_le_pow_right (n:=2) (by decide) (le_max_left (depth l) (depth r))
    have b := Nat.pow_le_pow_right (n:=2) (by decide) (le_max_right (depth l) (depth r))
    have h := L s.1.2
    have k := R s.2
    omega

theorem price {p : List ℕ} {t : Tree} {xs : List ℕ} (s : solves p t xs = true) (k : ℕ) :
    (k+1)*xs.length ≤ bill t xs + 2^k := by
  induction t generalizing k xs with
  | stop =>
    have h : xs.length ≤ 1 := by simpa [solves] using s
    rw [bill,zero_add]
    exact (Nat.mul_le_mul_left _ h).trans (by rw [Nat.mul_one];exact Nat.lt_two_pow_self)
  | ask q l r L R =>
    simp only [solves,Bool.and_eq_true] at s
    rw [bill]
    cases k with
    | zero => simp;omega
    | succ j =>
      have a := Nat.add_le_add (L s.1.2 j) (R s.2 j)
      rw [←Nat.mul_add,balance] at a
      rw [pow_succ,Nat.add_mul,one_mul]
      omega

theorem worst {t : Tree} (s : solves Twelve.all t (List.range 13) = true) : 4 ≤ depth t := by
  have h := capacity s
  rw [List.length_range] at h
  by_contra u
  have w := Nat.pow_le_pow_right (n:=2) (by decide) (show depth t ≤ 3 by omega)
  omega

theorem average {t : Tree} (s : solves Twelve.all t (List.range 13) = true) :
    49 ≤ bill t (List.range 13) := by
  have h := price s 4
  rw [List.length_range] at h
  omega

end Detect
