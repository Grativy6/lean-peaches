import Rays

namespace Fine
open Dial Fence Shell Sector Direction Sieve Race Horizon Shift Weave Echo Double Plate Rays
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {n m i j k a b c d p q u v x y r s h : Int}

def spot (h : Int) := decide (h=2584 ∨ h=4181) || far 1039000000 h
theorem all_slots : (upto 4448).all spot=true := by decide +kernel
theorem floor_price : check 4449 641782500=true := by decide +kernel
theorem after (m : Int) (u : 1559≤m) : Block 4449 m :=
  uniform (k:=1559) floor_price (by decide) (by decide) (by decide) u

theorem close_pair (a : 0≤i) (v : i<j) (t : 963≤m) (h : j-i<4449) (e : Twins m i j) :
    j-i=2584 ∨ j-i=4181 := by
  have p := List.all_eq_true.mp all_slots (j-i) (within.mpr (by omega))
  by_cases d : j-i=2584 ∨ j-i=4181
  · exact d
  have c : far 1039000000 (j-i)=true := by simpa [spot,d] using p
  obtain ⟨z,u,w⟩ := relative a v (by omega : 0<m) e
  have b : 1000000000000≤m*(1039000000-4449) := by omega
  have b1 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt h) (show 0≤m by omega)
  let k := j-i
  have l : 1039000000≤delta k z ∨ delta k z≤ -1039000000 := by
    simp only [far,decide_eq_true_eq] at c
    unfold delta k
    by_cases y : z≤2291796067500*(j-i)/6000000000000
    · left;omega
    right;omega
  unfold k at l
  rcases l with l|l
  · have := Int.mul_le_mul_of_nonneg_left l (show 0≤m by omega);omega
  have := Int.mul_le_mul_of_nonneg_left l (show 0≤m by omega)
  rw [Int.mul_neg] at this;omega

theorem specific (a : 0≤i) (v : i<j) (t : 0<m) (e : Twins m i j) :
    ∃ z,2*(m*(9*(j-i)-6*z))-2≤floor (m*(j-i)) ∧ floor (m*(j-i))≤2*(m*(9*(j-i)-6*z))+1 := by
  obtain ⟨z,d⟩ := projection e
  have p := Int.mul_pos t (show 0<j-i by omega)
  have f := subadd (Int.mul_nonneg (Int.le_of_lt t) a) (Int.le_of_lt p)
  rw [show m*i+m*(j-i)=m*j by grind] at f
  have u : 2*(near (m*j)-near (m*i))-2≤floor (m*(j-i)) ∧
      floor (m*(j-i))≤2*(near (m*j)-near (m*i))+1 := by
    change 2*((floor (m*j)+1)/2-(floor (m*i)+1)/2)-2≤_ ∧
      _≤2*((floor (m*j)+1)/2-(floor (m*i)+1)/2)+1
    omega
  rw [d] at u;exact ⟨z,u⟩

theorem ruled (a : 0≤i) (t : 963≤m) (e : Twins m i (i+2584)) : False := by
  by_cases q : m=963
  · subst m;obtain ⟨z,f⟩ := specific a (by omega : i<i+2584) (by decide) e
    rw [show i+2584-i=2584 by omega,show floor (963*2584)=33385281 by decide +kernel] at f;omega
  obtain ⟨z,u,w⟩ := relative a (by omega : i<i+2584) (by omega : 0<m) e
  rw [show i+2584-i=2584 by omega] at u w
  have l : 1038420000≤delta 2584 z ∨ delta 2584 z≤ -1038420000 := by unfold delta;omega
  rcases l with l|l
  · have := Int.mul_le_mul_of_nonneg_left l (show 0≤m by omega);omega
  have := Int.mul_le_mul_of_nonneg_left l (show 0≤m by omega);rw [Int.mul_neg] at this;omega
theorem few (m : Int) (t : 963≤m) :
    SafeThrough 4184 m ↔ ∀ i,0<i → i≤3 → ¬ Twins m i (i+4181) := by
  constructor
  · intro a i u v;exact a i _ u (by omega) (by omega)
  intro h i j a b g z
  rcases close_pair (Int.le_of_lt a) b t (by omega) z with p|p
  · rw [show j=i+2584 by omega] at z;exact ruled (Int.le_of_lt a) t z
  rw [show j=i+4181 by omega] at z;exact h i a (by omega) z

def check3 (m : Int) := (upto 3).all fun i => display m i != display m (i+4181)
theorem check_iff (t : 963≤m) : check3 m=true ↔ SafeThrough 4184 m := by
  simp only [check3,List.all_eq_true,within,bne_iff_ne,few _ t,agree]
  exact ⟨fun a i g f =>  a i ⟨g,f⟩,fun a i g => a i g.1 g.2⟩
theorem first_win : SafeThrough 4184 963 := (check_iff (by decide : (963:Int)≤963)).mp (by decide +kernel)
theorem last_failure : Twins 1537 1 4182 := agree.mpr (by decide +kernel)
theorem patch : (upto 21).all (fun i => check3 (i+1537))=true := by decide +kernel
theorem tail (g : 1538≤m) : SafeThrough 4184 m := by
  by_cases u : 1559≤m
  · exact fun _ _ a b c => after m u _ _ (by omega) b (by omega)
  have d := List.all_eq_true.mp patch (m-1537) (within.mpr (by omega))
  rw [show m-1537+1537=m by omega] at d
  exact (check_iff (by omega : 963≤m)).mp d
theorem threshold : (∀ i,m≤i → SafeThrough 4184 i) ↔ 1538≤m := by
  constructor
  · intro k
    by_cases a : 1538≤m
    · exact a
    exact (k 1537 (by omega) 1 4182 (by decide) (by decide) (by decide) last_failure).elim
  intro k i g;exact tail (by omega)
end Fine
