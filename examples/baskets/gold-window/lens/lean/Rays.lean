import Plate

namespace Rays
open Dial Fence Shell Sector Direction Sieve Race Horizon Shift Weave Echo Double Plate
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {n m i j k a b c d p q u v x y r s h : Int}

def cell (m a b : Int) := m*a/(a+b)
def tag (m a b : Int) := cell m a b%m
def small (a b : Int) := 0<a ∧ 0≤b ∧ norm a b≤65535
def Works (k : Nat) := ∀ a b c d,small a b → small c d →
    (tag (2^k) a b=tag (2^k) c d ↔ a*d=b*c)

theorem cap (p : small a b) : 0<a+b ∧ a+b≤295 := by
  obtain ⟨x,y,z⟩ := p
  have t := Int.sq_nonneg (a-b)
  rw [Int.pow_succ,Int.pow_one] at t
  have g : 3*((a+b)*(a+b))+(a-b)*(a-b)=4*norm a b := by unfold norm;grind
  by_cases v : 296≤a+b
  · have h := Int.mul_self_le_mul_self (by decide : (0:Int)≤296) v;omega
  omega
theorem part (p : small a b) :
    cell m a b*(a+b)≤m*a ∧ m*a<(cell m a b+1)*(a+b) :=
  ⟨Int.ediv_mul_le _ (by have := cap p;omega),Int.lt_ediv_add_one_mul_self _ (cap p).1⟩
theorem bounds (p : small a b) (g : 131072≤m) : 1≤cell m a b ∧ cell m a b≤m := by
  have t := cap p
  constructor
  · apply (Int.le_ediv_iff_mul_le t.1).mpr
    have h := Int.mul_le_mul_of_nonneg_left (show 1≤a from p.1) (show 0≤m by omega)
    rw [Int.mul_one] at h;omega
  have h : cell m a b<m+1 := by
    apply (Int.ediv_lt_iff_lt_mul t.1).mpr
    have x := Int.mul_nonneg (by omega : 0≤m) p.2.1;grind
  omega

theorem unwrap (_g : 131072≤m) (h : 1≤x ∧ x≤m) (j : 1≤y ∧ y≤m) (a : x%m=y%m) : x=y := by
  by_cases e : x=m
  · subst x
    by_cases v : y=m
    · exact v.symm
    rw [Int.emod_eq_of_lt (by omega : 0≤y) (by omega),Int.emod_self] at a;omega
  rw [Int.emod_eq_of_lt (by omega : 0≤x) (by omega)] at a
  by_cases v : y=m
  · subst y;rw [Int.emod_self] at a;omega
  rw [Int.emod_eq_of_lt (by omega : 0≤y) (by omega)] at a;exact a

theorem opposite (x : 0<a+b) (y : 0<c+d) (v : (a+b)*(c+d)<m)
    (h : k*(a+b)≤m*a) (e : m*c<(k+1)*(c+d)) : b*c≤a*d := by
  by_cases u : b*c≤a*d
  · exact u
  have z := Int.mul_pos x y
  have i := Int.mul_lt_mul_of_pos_right e x
  have j := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt y)
  have r := Int.mul_le_mul_of_nonneg_left (show a*d+1≤b*c by omega) (show 0≤m by omega)
  grind
theorem aligned (x : small a b) (y : small c d) (v : a*d=b*c) :
    cell m a b≤cell m c d := by
  apply (Int.le_ediv_iff_mul_le (cap y).1).mpr
  have h := Int.mul_le_mul_of_nonneg_right (part (m:=m) x).1 (Int.le_of_lt (cap y).1)
  by_cases p : cell m a b*(c+d)≤m*c
  · exact p
  have i := Int.mul_lt_mul_of_pos_right (Int.lt_of_not_ge p) (cap x).1
  have t := congrArg (fun j => m*j) v
  grind
theorem faithful (x : small a b) (y : small c d) (g : 131072≤m) :
    tag m a b=tag m c d ↔ a*d=b*c := by
  constructor
  · intro q
    have h := unwrap g (bounds x g) (bounds y g) q
    have u := part (m:=m) x;have v := part (m:=m) y;rw [h] at u
    obtain ⟨i,j⟩ := cap x;obtain ⟨r,s⟩ := cap y
    have z : (a+b)*(c+d)<m := by
      have t := Int.mul_le_mul_of_nonneg_right j (Int.le_of_lt r);omega
    have z' : (c+d)*(a+b)<m := by rw [Int.mul_comm];exact z
    have w := opposite i r z u.1 v.2;have p := opposite r i z' v.1 u.2
    rw [Int.mul_comm d,Int.mul_comm c] at p;omega
  intro v;unfold tag
  have t : c*b=d*a := by grind
  rw [Int.le_antisymm (aligned (m:=m) x y v) (aligned y x t)]
theorem divide (u : 0<k) (x : small a b) :
    cell (m*k) a b/k=cell m a b := by
  unfold cell
  rw [Int.ediv_ediv_of_nonneg (Int.le_of_lt (cap x).1)]
  rw [show m*k*a=m*a*k by grind]
  rw [Int.mul_comm (m*a) k,Int.mul_comm (a+b) k,Int.mul_ediv_mul_of_pos _ _ u]
theorem minimum (k : Nat) : Works k ↔ 17≤k := by
  constructor
  · intro h
    by_cases t : 17≤k
    · exact t
    have e : 16=k+(16-k) := by omega
    have r : cell (2^16) 51 205=cell (2^16) 52 209 := by decide
    rw [e,Int.pow_add] at r
    have y := congrArg (fun v : Int => v/2^(16-k)) r
    have g := Int.pow_pos (m:=16-k) (by decide : (0:Int)<2)
    change cell _ _ _ / _ = cell _ _ _ / _ at y
    rw [divide g (by unfold small;decide),divide g (by unfold small;decide)] at y
    have z := (h 51 205 52 209 (by unfold small;decide) (by unfold small;decide)).mp (congrArg (fun v => v%(2^k)) y)
    contradiction
  intro g a b c d x y
  have t := Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide : 0<2) g)
  rw [Int.natCast_pow,Int.natCast_pow] at t
  exact faithful x y t
end Rays
