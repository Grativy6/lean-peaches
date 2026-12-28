import Layouts

namespace ThreeMarks
open Layouts
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000



-- X1 is the least significant bit. All four y changes are implicit.
def common : Nat := 1 + 2 + 4 + 8
def a : Nat := common ||| 16
def b : Nat := common ||| 128
def c : Nat := common ||| 256
def joined : Nat := a ||| b ||| c
def key : Nat := 1 + 4 + 16 + 128 + 256

def raised (m : Nat) : Nat :=
  1 * (subset 1 m).toNat +
  2 * (subset 2 m).toNat +
  4 * (subset 4 m).toNat +
  8 * (subset 8 m).toNat +
  16 * (subset 16 m).toNat +
  32 * (subset 32 m).toNat +
  64 * (subset 64 m).toNat +
  128 * (subset 128 m).toNat +
  256 * (subset 256 m).toNat +
  512 * (subset 512 m).toNat +
  1024 * (subset 1024 m).toNat

theorem rebuild_law (m : Nat) (h : m < 2048) : raised m = m := by
  have z : grid.all (fun t => raised t == t)=true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp z m ((grid_law m).mpr h))

theorem cap_law (m n : Nat) (h : m < 2048) (k : n < 2048) : m ||| n < 2048 :=
  Nat.or_lt_two_pow (n:=11) h k

theorem left_law (m n : Nat) : subset m (m ||| n)=true := by
  unfold subset
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_or]
  cases m.testBit i <;> rfl

theorem right_law (m n : Nat) : subset n (m ||| n)=true := by
  rw [Nat.or_comm]
  exact left_law _ _

theorem grow_law (m n : Nat) (h : m<2048) (k : n<2048) (s : subset m n=true) (diff : m≠n) :
    weight m < weight n := by
  have le (v : Nat) : (subset v m).toNat ≤ (subset v n).toNat := by
    cases z : subset v m with
    | false => exact Nat.zero_le _
    | true => rw [trans_law z s]; exact Nat.le_refl _
  have u := rebuild_law m h
  have v := rebuild_law n k
  let ok (x y i j : Nat) := x < y ∨ (x=y ∧ i=j)
  have add {x y i j r t k l : Nat} (a : ok x y i j) (b : ok r t k l) : ok (x+r) (y+t) (i+k) (j+l) := by
    unfold ok at *; omega
  have lift (t : Nat) : ok (subset t m).toNat (subset t n).toNat
      (t*(subset t m).toNat) (t*(subset t n).toNat) := by
    rcases Nat.eq_or_lt_of_le (le t) with q|q
    · exact Or.inr ⟨q,congrArg (fun j => t*j) q⟩
    exact Or.inl q
  have result : ok (weight m) (weight n) (raised m) (raised n) :=
    add (add (add (add (add (add (add (add (add (add (lift 1) (lift 2)) (lift 4)) (lift 8)) (lift 16)) (lift 32)) (lift 64)) (lift 128)) (lift 256)) (lift 512)) (lift 1024)
  exact result.resolve_right (fun h => diff (u.symm.trans (h.2.trans v)))

theorem records_law : a=31 ∧ b=143 ∧ c=271 ∧ joined=415 ∧ key=405 ∧
    weight a=5 ∧ weight b=5 ∧ weight c=5 ∧
    weight (a ||| b)=6 ∧ weight (a ||| c)=6 ∧ weight (b ||| c)=6 ∧ weight joined=7 ∧
    a≠b ∧ b≠c ∧ a≠c := by decide +kernel

theorem winner_law : winners.filter (fun t => subset t joined) = [key] ∧
    subset key joined=true ∧ winners.contains key=true ∧ five key=true := by decide +kernel

theorem shields_law : maximal.filter (fun t => subset (a ||| b) t) = [255] ∧
    maximal.filter (fun t => subset (a ||| c) t) = [383] ∧
    maximal.filter (fun t => subset (b ||| c) t) = [495] := by decide +kernel

theorem common_law : weight (a &&& b &&& c)=4 ∧ a &&& b=common ∧ a &&& c=common ∧ b &&& c=common ∧
    weight (key &&& common)=2 ∧ subset key (a ||| b)=false ∧
    subset key (a ||| c)=false ∧ subset key (b ||| c)=false := by decide +kernel
end ThreeMarks
