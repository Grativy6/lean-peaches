import SelectSign
import Rounding
import BandCount

namespace Ends
open Stripes.Binary
def prefixMarks : List (ℕ × ℕ × Bool) :=
  [(114, 56, false),
   (164, 106, true),
   (214, 156, false),
   (272, 205, true),
   (359, 263, false),
   (489, 350, true),
   (676, 477, false),
   (960, 666, false),
   (1381, 949, false),
   (2012, 1370, false),
   (2955, 2001, true),
   (4363, 2942, true),
   (6475, 4350, false),
   (9640, 6462, false),
   (14386, 9626, true),
   (21500, 14371, true),
   (32168, 21483, false),
   (48169, 32153, true),
   (72166, 48153, true),
   (108158, 72148, false),
   (162143, 108140, false),
   (243117, 162123, true),
   (364578, 243099, false),
   (546763, 364558, false),
   (820040, 546743, false),
   (1229952, 820020, true),
   (1844819, 1229931, false),
   (2767116, 1844798, true),
   (4150558, 2767093, false),
   (6225718, 4150535, true),
   (9338454, 6225695, true)]
def finalMarks := prefixMarks ++ [(12582825,8388609,false)]
def priorMarks := prefixMarks ++ [(12582816,8388603,false)]

def matchesAt (x j : ℕ) (b : Bool) := x.testBit j == b && x.testBit (j+1) == !b
def documented (rows : List (ℕ × ℕ × Bool)) :=
  (rows.all fun (_,j,b) => matchesAt control j b) = true
def points (rows : List (ℕ × ℕ × Bool)) := rows.map fun (m,j,_) => (m,j)

theorem recorded : points finalMarks=revised ∧ documented finalMarks ∧
    points priorMarks=originalDepth ∧ documented priorMarks := by
  unfold documented
  decide +kernel

theorem old_ends : control.testBit 8388604=true ∧
    control.testBit 8388605=true ∧ control.testBit 8388606=true := by decide +kernel

theorem pair_data {m : ℕ} (late : 28 ≤ m) :
    ∃ y z, y≠z ∧ y+z=3*2^(m-6) ∧ (∀ x, Mirror m x ↔ x=y ∨ x=z) := by
  obtain ⟨y,z,diff,together,unique,_⟩ := all_signs late
  exact ⟨y,z,diff,together,unique⟩

def address (m y b : ℕ) := 2^m*right 1 3 m y+b

theorem unique {m n y z b c : ℕ}
    (late : 28 ≤ m) (other : 28 ≤ n) (left : Mirror m y) (pair : Mirror n z)
    (small : b ≤ 1) (one : c ≤ 1) (eq : address m y b=address n z c) :
    m=n ∧ y=z ∧ b=c := by
  have even (w : ℕ) (hw : 28 ≤ w) : 2 ∣ (2:ℕ)^w :=
    dvd_pow_self 2 (by omega)
  have odd (w k : ℕ) (hw : 28 ≤ w) (hk : Mirror w k) : ¬2 ∣ right 1 3 w k := by
    have part : 2 ∣ (2:ℕ)^(w-3)*1 := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    have odd := Nat.odd_iff.mp hk.odd
    unfold right
    omega
  unfold address at eq
  have a := dvd_mul_of_dvd_left (even m late) (right 1 3 m y)
  have d := dvd_mul_of_dvd_left (even n other) (right 1 3 n z)
  have same : b=c := by omega
  have prod : 2^m*right 1 3 m y=2^n*right 1 3 n z := by omega
  have notLower (x W t s : ℕ) (lx : 28 ≤ x) (hx : Mirror x t)
      (pay : 2^x*right 1 3 x t=2^W*s) : W ≤ x := by
    by_contra! gt
    have div : 2^(x+1) ∣ 2^x*right 1 3 x t := by
      rw [pay];exact dvd_mul_of_dvd_left (pow_dvd_pow _ gt) _
    rw [pow_succ] at div
    exact odd x t lx hx (Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos x) div)
  have indices := Nat.le_antisymm (notLower n m z _ other pair prod.symm)
    (notLower m n y _ late left prod)
  subst n
  have mem := Nat.mul_left_cancel (Nat.two_pow_pos m) prod
  unfold right at mem
  exact ⟨rfl,by omega,same⟩
end Ends
