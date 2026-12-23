import DiskTest
namespace Window.Delay
open Polynomial Stripes Window.Settling

-- Coefficients, low first. Everything above the end reads as zero.
abbrev Tape := List ℤ
def atIndex (xs : Tape) (j : ℕ) := xs[j]?.getD 0
def Represents (xs : Tape) (P : ℤ[X]) := ∀ i, atIndex xs i=P.coeff i

def plus (xs ys : Tape) : Tape :=
  List.zipWithAll (fun a b => a.getD 0 + b.getD 0) xs ys

def times (a : ℤ) (xs : Tape) := xs.map fun x => a*x

def linear (a b : ℤ) (xs : Tape) := plus (times a xs) (0 :: times b xs)

theorem plus_at (xs ys : Tape) (i : ℕ) :
    atIndex (plus xs ys) i=atIndex xs i+atIndex ys i := by
  simp only [atIndex,plus,List.getElem?_zipWithAll]
  cases xs[i]? <;> cases ys[i]? <;> simp

theorem times_at (a : ℤ) (xs : Tape) (i : ℕ) :
    atIndex (times a xs) i=a*atIndex xs i := by
  simp only [times,atIndex,List.getElem?_map]
  cases xs[i]? <;> simp

theorem Represents.plus {xs ys : Tape} {P Q : ℤ[X]} (x : Represents xs P)
    (y : Represents ys Q) : Represents (plus xs ys) (P+Q) := by
  intro i
  rw [plus_at,x i,y i,coeff_add]

theorem Represents.times (a : ℤ) {xs : Tape} {P : ℤ[X]} (x : Represents xs P) :
    Represents (times a xs) (C a*P) := by
  intro i
  rw [times_at,x i,coeff_C_mul]

theorem Represents.next {xs : Tape} {P : ℤ[X]} (x : Represents xs P) :
    Represents (0 :: xs) (X*P) := by
  rintro (_|i)
  · rw [coeff_X_mul_zero];rfl
  · rw [coeff_X_mul]
    exact x i

theorem Represents.linear (a b : ℤ) {xs : Tape} {P : ℤ[X]} (x : Represents xs P) :
    Represents (linear a b xs) ((C a+C b*X)*P) := by
  rw [add_mul,show C b*X*P=X*(C b*P) by ring]
  exact (x.times a).plus (x.times b).next

theorem unit_tape : Represents [1] 1 := by
  rintro (_|i)
  · simp [atIndex]
  · simp [atIndex,coeff_one]

-- Construct the polynomial for a disk from k and its address. No
-- sample of the report count is an input.
def build (d r : ℕ) : ℕ → Tape × Tape
  | 0 => ([1],[1])
  | j+1 =>
    let pair := build d r j
    let next := linear ((r:ℤ)-j) (2^d) pair.1
    (next,plus (times (j+1:ℤ) pair.2) next)

def tape (k d r : ℕ) := (build d r k).2

theorem build_ok (d r k : ℕ) :
    Represents (build d r k).1 (onDisk r d (falling k)) ∧
    Represents (build d r k).2 (disk k d r) := by
  induction k with
  | zero => simpa [build,disk,onDisk,falling,cleared] using unit_tape
  | succ j ih =>
    have next := ih.1.linear ((r:ℤ)-j) ((2:ℤ)^d)
    have eq : onDisk r d (falling (j+1)) =
        (C ((r:ℤ)-j)+C ((2:ℤ)^d)*X)*onDisk r d (falling j) := by
      rw [falling,onDisk,mul_comp,sub_comp,C_comp,X_comp,map_sub,add_sub_right_comm]
      rfl
    have e : disk (j+1) d r=C ((j:ℤ)+1)*disk j d r+onDisk r d (falling (j+1)) := by
      rw [disk,cleared,onDisk,add_comp,mul_comp,C_comp];rfl
    rw [e,eq]
    exact ⟨next,(ih.2.times _).plus next⟩

theorem tape_ok (k d r : ℕ) : Represents (tape k d r) (disk k d r) := (build_ok _ _ _).2

end Window.Delay
