import DeepWindow

noncomputable section
namespace Stripes.Deep
open Stripes.Continue Center Density Frequency Moments Polynomial

variable {x a n p d m N k y h q i j : ℕ}

def widthAt (d m : ℕ) := d+2*(m-1)
def test (k a d p N m y q : ℕ) :=
  High (read k a d N y) ((baseOrder d p+2*m+q:ℕ):ℤ)
def costAtNode (k a d m y : ℕ) := loss (Window.Settling.cleared k) (addr a d y) (d+m)

/-- A single observation of the pair at a later address. -/
structure Live (k a n p d m y : ℕ) : Prop where
  root : Transfer k a n p d
  odd : Odd y
  bound : y < 2^m
  here : indexAt k a d m y=3

theorem Live.pos (b : Live k a n p d m y) : 1 ≤ m := by
  by_contra! bad
  have lt := b.bound
  rw [show m=0 by omega,pow_zero] at lt
  obtain ⟨j,hj⟩ := b.odd
  omega

theorem odd_right (odd : Odd y) (pos : 1 ≤ m) : Odd (y+2^m) := by
  have dv : 2 ∣ 2^m := dvd_trans (by decide : 2 ∣ 2^1) (pow_dvd_pow _ pos)
  obtain ⟨i,h⟩ := odd
  exact ⟨i+2^m/2,by omega⟩

theorem Live.layer (b : Live k a n p d m y) (r : Reach d p m N) :
    a ≤ min k N ∧ ∃ s, Layer (rest a d (min k N)) s 0 ∧
      Layer (onDisk y m (poly k a d N)) (s+baseOrder d p+2*m) 2 := by
  obtain ⟨low,s,unit,start⟩ := b.root.parent r.cover r.short
  have degree := short_index b.root r b.odd b.bound
  rw [b.here] at degree
  exact ⟨low,s,unit,carried start b.bound (Nat.succ.inj degree)⟩

theorem test_node {s : ℕ} (le : a ≤ min k N) (short : N < 2^d)
    (unit : Layer (rest a d (min k N)) s 0) (p q : ℕ) (odd : Odd (y+2^m*i)) :
    (2:ℤ)^(s+baseOrder d p+2*m+q) ∣
      (onDisk y m (poly k a d N)).eval (i:ℤ) ↔ test k a d p N m (y+2^m*i) q := by
  rw [eval_disk,show s+baseOrder d p+2*m+q=s+(baseOrder d p+2*m+q) by omega]
  exact evaluation le short unit odd _

theorem Live.minimum (b : Live k a n p d m y) (r : Reach d p m N) :
    test k a d p N m y 0 ∧ test k a d p N m (y+2^m) 0 := by
  obtain ⟨le,s,unit,held⟩ := b.layer r
  have all (i : ℕ) (odd : Odd (y+2^m*i)) : test k a d p N m (y+2^m*i) 0 := by
    apply (test_node le r.short unit p 0 odd).mp
    have dv := Polynomial.eval_dvd (x:=(i:ℤ)) held.divides
    rwa [eval_C] at dv
  exact ⟨by simpa using all 0 (by simpa using b.odd),
    by simpa using all 1 (by simpa using odd_right b.odd b.pos)⟩

theorem Live.decision (b : Live k a n p d m y) (r : Reach d p (m+1) N) :
    0 < indexAt k a d (m+1) y ∧ 0 < indexAt k a d (m+1) (y+2^m) ∧
    Branch (test k a d p N m y 1) (test k a d p N m (y+2^m) 1)
      (test k a d p N m y 2) (test k a d p N m (y+2^m) 2)
      (indexAt k a d (m+1) y-1) (indexAt k a d (m+1) (y+2^m)-1) := by
  have lt := b.bound
  have odd := odd_right b.odd b.pos
  have l := short_index b.root r b.odd (by rw [pow_succ];omega)
  have h := short_index b.root r odd (by rw [pow_succ];omega)
  refine ⟨by omega,by omega,?_⟩
  obtain ⟨le,s,unit,held⟩ := b.layer (r.earlier (Nat.le_succ _))
  have w := branch held
  have left (q : ℕ) := test_node le r.short unit p q (i:=0) (m:=m) (y:=y) (by simpa using b.odd)
  have right (q : ℕ) := test_node le r.short unit p q (i:=1) (m:=m) (y:=y) (by simpa using odd)
  simp only [mul_zero,mul_one,add_zero] at left right
  rw [left,right,left,right,nesting,nesting,mul_zero,mul_one,add_zero] at w
  rwa [← l,← h,Nat.add_sub_cancel,Nat.add_sub_cancel]

theorem Live.balance (b : Live k a n p d m y) :
    costAtNode k a d m y + indexAt k a d (m+1) y +
      indexAt k a d (m+1) (y+2^m)=4 := by
  have bill := Flow.balance k (address b.root.seed.1 b.bound)
  rw [← indexAt,b.here] at bill
  rw [costAtNode,indexAt,indexAt,plus,← Nat.add_assoc]
  exact bill

end Stripes.Deep
