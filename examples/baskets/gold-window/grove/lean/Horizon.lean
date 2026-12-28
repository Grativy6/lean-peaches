import Race

namespace Horizon
open Dial Fence Shell Sector Direction Sieve Race
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {n m i j k a b c d p q u v x y r s h : Int}

def SafeThrough (n m : Int) := ∀ i j,0<i → i<j → j≤n → ¬Twins m i j
def rowSafe (m i j : Int) := decide (i≥j) || display m i != display m j
def table (n m : Int) := (upto n).all fun j => (upto n).all fun i => rowSafe m i j
def far (b i : Int) :=
  let x := 2291796067500*i%6000000000000
  decide (b≤x ∧ x≤6000000000000-b)
def check (n b : Int) := (upto (n-1)).all (far b)

theorem indexed : table n m=true ↔ SafeThrough n m := by
  simp only [table,List.all_eq_true,within,rowSafe,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne]
  constructor
  · intro a i j t k e f
    have h := a j (by omega) i (by omega)
    exact h.elim (fun _ => by omega) (fun w => w (agree.mp f))
  intro g j u i v
  by_cases a : i≥j
  · exact .inl a
  exact .inr (fun w => g i j v.1 (by omega) u.2 (agree.mpr w))

theorem separates (g : check n b=true) (v : 0<h) (w : h<n) (z : Int) :
    b≤delta h z ∨ delta h z≤ -b := by
  have q := List.all_eq_true.mp g h (within.mpr (by omega))
  simp only [far,decide_eq_true_eq] at q
  let r := 2291796067500*h/6000000000000
  have t : delta h z=2291796067500*h%6000000000000+6000000000000*(r-z) := by unfold delta r;omega
  by_cases a : z≤r
  · left;omega
  right;omega

theorem grant (s : check n b=true) (v : 0<m) (u : 1000000000000≤m*(b-n)) :
    SafeThrough n m := by
  intro i j x y k e
  have w := Int.mul_le_mul_of_nonneg_left k (Int.le_of_lt v)
  obtain ⟨z,r,g⟩ := strip x y v e
  rw [Int.mul_sub] at u
  rcases separates s (show 0<j-i by omega) (by omega) z with a|a
  · have := Int.mul_le_mul_of_nonneg_left a (Int.le_of_lt v);omega
  have := Int.mul_le_mul_of_nonneg_left a (Int.le_of_lt v);rw [Int.mul_neg] at this;omega

theorem later (s : check n b=true) (v : 0<k) (a : 1000000000000≤k*(b-n)) (d : n≤b) (r : k≤m) :
    SafeThrough n m := by
  have := Int.mul_le_mul_of_nonneg_right r (show 0≤b-n by omega)
  exact grant s (by omega) (by omega)
theorem far377 : check 377 11516272500=true := by decide +kernel
theorem far17 : check 17 200000000017=true := by decide +kernel
theorem works377 (a : 87≤m) : SafeThrough 377 m :=
  later (k:=87) far377 (by decide) (by decide) (by decide) a
theorem works17 (a : 5≤m) : SafeThrough 17 m :=
  later (k:=5) far17 (by decide) (by decide) (by decide) a

def bets : List Int := [48,89,7,109,37]
def bad (m : Int) := bets.any fun i =>
  decide (0<i ∧ i+233≤377) && display m i == display m (i+233)
theorem alternatives : (upto 86).all bad=true := by decide +kernel
theorem blocked (a : 0<m) (b : m<87) : ¬SafeThrough 377 m := by
  obtain ⟨i,_,c⟩ := List.any_eq_true.mp (List.all_eq_true.mp alternatives m (within.mpr (by omega)))
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at c
  exact fun q => q _ _ c.1.1 (by omega) c.1.2 (agree.mpr c.2)
theorem full_disk (a : 0<m) : SafeThrough 377 m ↔ 87≤m := by
  refine ⟨fun h => ?_,works377⟩
  by_cases k : 87≤m
  · exact k
  exact (blocked a (by omega) h).elim
theorem tiny (a : 0<m) : SafeThrough 17 m ↔ 3≤m := by
  constructor
  · intro g
    have b : table 17 m=true := indexed.mpr g
    have k : table 17 1=false ∧ table 17 2=false := by decide +kernel
    by_cases e : 3≤m
    · exact e
    rcases (show m=1 ∨ m=2 by omega) with rfl|rfl <;> simp_all
  intro h
  by_cases e : 5≤m
  · exact works17 e
  apply indexed.mp
  rcases (show m=3 ∨ m=4 by omega) with rfl|rfl <;> decide +kernel
theorem contrary : SafeThrough 24 5 ∧ ¬SafeThrough 24 6 := by
  rw [←indexed,←indexed];decide +kernel
end Horizon
