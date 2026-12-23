import OddMultiple

/- Why did the unshifted multiplier fail for even allowances?
   The first unpaired term stays in every row. Characterize all
   multipliers and all constant remainders, even on a late tail. -/
namespace Window.Warning.Even
open Window.K

def Affine (start k c r : Nat) : Prop :=
  ∀ n : Nat, start ≤ n → c * ways n k % (n+1) = r % (n+1)

def common : Nat → Nat
  | 0 => 1
  | m+1 => Nat.lcm (common m) (2*m+2)

theorem common_pos (m : Nat) : 0 < common m := by
  induction m with
  | zero => decide
  | succ m ih => exact Nat.lcm_pos ih (by omega)

-- Equality modulo a multiple implies equality modulo the original number.
private theorem shrink {a b q d : Nat} (dv : d ∣ q) (eq : a%q = b%q) :
    a%d = b%d := by
  rw [← Nat.mod_mod_of_dvd a dv,eq,Nat.mod_mod_of_dvd b dv]

theorem all_from_tail (start k c r : Nat) (h : Affine start k c r) :
    Affine 0 k c r := by
  intro n _
  let t := (n+1)^(k+1)*start
  have lo : start ≤ t := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have per : (n+1)^(k+1) ∣ t := Nat.dvd_mul_right _ _
  have d : n+1 ∣ t := Nat.dvd_trans
    (show n+1 ∣ (n+1)^(k+1) by rw [Nat.pow_succ];exact Nat.dvd_mul_left _ _) per
  have sub : n+1 ∣ n+t+1 := by
    rw [Nat.add_right_comm]
    exact Nat.dvd_add (Nat.dvd_refl _) d
  have hit := shrink sub (h (n+t) (by omega))
  rw [←Nat.mul_mod_mod, Odd.ways_shift (n+1) k n t
    (Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega)) per),Nat.mul_mod_mod] at hit
  exact hit

-- The remainder is forced. It cannot be tuned to the desired conclusion.
theorem forced (start m c r : Nat) (h : Affine start (2*m) c r) : c = r := by
  let q := c+r+1
  let n := q^(2*m+1)-1
  have e : n+1 = q^(2*m+1) := Nat.sub_add_cancel (Nat.pow_pos (Nat.succ_pos _))
  have d : q ∣ n+1 := by rw [e,Nat.pow_succ];exact Nat.dvd_mul_left _ _
  have p := Odd.before_return q m n (by rw [e]; exact Nat.pow_dvd_pow _ (by omega))
  have hit := shrink d (all_from_tail _ _ _ _ h n (by omega))
  rwa [←Nat.mul_mod_mod,p,Nat.mul_mod_mod,Nat.mul_one,
    Nat.mod_eq_of_lt (show c<q by unfold q;omega),
    Nat.mod_eq_of_lt (show r<q by unfold q;omega)] at hit

-- Pair entries (1,2), (3,4), ... . Entry 0 contributes exactly one.
theorem scale_suffices (m c : Nat) (hc : common m ∣ c) : Affine 0 (2*m) c c := by
  induction m with
  | zero => intro n _; simp [zero_limit]
  | succ m ih =>
    have old := ih (Nat.dvd_trans (Nat.dvd_lcm_left _ _) hc)
    have dv := Nat.dvd_trans (Nat.dvd_lcm_right (common m) (2*m+2)) hc
    intro n _
    have pair : n+1 ∣ c * (choose n (2*m+1) + choose n (2*m+2)) := by
      obtain ⟨w,hw⟩ := dv
      rw [hw,Nat.mul_comm (2*m+2),Nat.mul_assoc,adjacent n (2*m+1)]
      exact Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _)
    rw [show 2*(m+1) = 2*m+1+1 by omega,increment,increment n (2*m),
        Nat.add_assoc,Nat.mul_add,←Nat.add_mod_mod,Nat.mod_eq_zero_of_dvd pair,Nat.add_zero]
    exact old n (by omega)

-- At row j-1 the count through j-2 is one short of saturation.
-- Subtracting it from the full count forces the next even denominator.
theorem scale_necessary (m c : Nat) (h : Affine 0 (2*m) c c) : common m ∣ c := by
  suffices stronger : ∀ j, j ≤ m → common j ∣ c from stronger m (Nat.le_refl _)
  intro j
  induction j with
  | zero => exact fun _ => Nat.one_dvd _
  | succ j ih =>
    intro le
    have prev := ih (by omega)
    rw [common]
    apply Nat.lcm_dvd prev
    have old := scale_suffices j c prev (2*j+1) (by omega)
    have full := h (2*j+1) (by omega)
    have eq := full.trans old.symm
    have one := complementary (2*j) 0
    rw [zero_limit,Nat.add_zero] at one
    rw [saturated _ _ (by omega),←one,Nat.mul_add,Nat.mul_one] at eq
    have drop (x d : Nat) (e : (x+c) % d = x % d) : d ∣ c := by
      obtain ⟨u,v,uv⟩ := Nat.mod_eq_mod_iff.mp e
      have base : c % d = 0 % d := Nat.mod_eq_mod_iff.mpr ⟨u,v,by omega⟩
      exact Nat.dvd_of_mod_eq_zero (base.trans (Nat.zero_mod _))
    exact drop (c*ways (2*j+1) (2*j)) (2*j+2) eq

theorem affine_iff (start m c r : Nat) :
    Affine start (2*m) c r ↔ c = r ∧ common m ∣ c := by
  constructor
  · intro h
    have e := forced _ _ _ _ h
    subst r
    exact ⟨rfl,scale_necessary _ _ (all_from_tail _ _ _ _ h)⟩
  · rintro ⟨rfl,d⟩ n _
    exact scale_suffices _ _ d n (by omega)

theorem power_filter (m n b : Nat) (h : ways n (2*m) = 2^b) :
    n+1 ∣ common m * (2^b-1) := by
  have e := scale_suffices _ _ (Nat.dvd_refl (common m)) n (by omega)
  rw [h] at e
  have pos : 1 ≤ 2^b := Nat.two_pow_pos b
  have hm : common m * (2^b-1) + common m = common m * 2^b := by
    rw [←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel pos]
  obtain ⟨u,v,uv⟩ := Nat.mod_eq_mod_iff.mp e
  rw [← hm] at uv
  have base : common m * (2^b-1) % (n+1) = 0 % (n+1) :=
    Nat.mod_eq_mod_iff.mpr ⟨u,v,by omega⟩
  exact Nat.dvd_of_mod_eq_zero (base.trans (Nat.zero_mod _))

theorem fourteen_affine (start c r : Nat) :
    Affine start 14 c r ↔ c = r ∧ 840 ∣ c := affine_iff start 7 c r

theorem fourteen_filter (n b : Nat) (h : ways n 14 = 2^b) :
    n+1 ∣ 840 * (2^b-1) := power_filter 7 n b h

-- The same question with an arbitrary constant on odd columns forces
-- that constant to vanish. This also covers the one-swap case.
theorem forced_odd (start m c r : Nat) (h : Affine start (2*m+1) c r) : r=0 := by
  let q := r+1
  let n := q^(2*m+2)-1
  have e : n+1 = q^(2*m+2) := Nat.sub_add_cancel (Nat.pow_pos (Nat.succ_pos _))
  have d : q ∣ n+1 := by rw [e,Nat.pow_succ];exact Nat.dvd_mul_left _ _
  have p := Odd.before_return q m n (by rw [e]; exact Nat.pow_dvd_pow _ (by omega))
  have hit := shrink d (all_from_tail _ _ _ _ h n (by omega))
  have t := Odd.ways_shift q (2*m+1) 0 (n+1)
    (by rw [e]; exact Nat.pow_dvd_pow _ (by omega))
  rw [Nat.zero_add,ways,ways] at t
  have zero : ways n (2*m+1) % q = 0 := by
    obtain ⟨u,v,uv⟩ := Nat.mod_eq_mod_iff.mp (t.trans p.symm)
    have dv : ways n (2*m+1) % q = 0 % q := Nat.mod_eq_mod_iff.mpr ⟨u,v,by omega⟩
    exact dv.trans (Nat.zero_mod _)
  rw [←Nat.mul_mod_mod,zero,Nat.mul_zero,Nat.zero_mod,
      Nat.mod_eq_of_lt (show r < q by unfold q;omega)] at hit
  exact hit.symm

theorem odd_affine_iff (start m c r : Nat) :
    Affine start (2*m+1) c r ↔ r = 0 ∧ Odd.common m ∣ c := by
  constructor
  · intro h
    have e := forced_odd _ _ _ _ h
    subst r
    refine ⟨rfl,(Odd.odd_clears_iff start m c).mp ?_⟩
    intro n lo
    exact Nat.dvd_of_mod_eq_zero ((h n lo).trans (Nat.zero_mod _))
  · rintro ⟨rfl,dc⟩ n _
    exact (Nat.mod_eq_zero_of_dvd (Odd.clear_odd m n c dc)).trans (Nat.zero_mod _).symm

theorem fourteen_cap (n : Nat) (h : Extra n 14) : ¬ 16 ∣ n+1 := by
  obtain ⟨_,b,hb⟩ := (power_iff _ _).mp h
  have le := lower_half _ _ h
  have pos : 0 < b := by
    have h1 : ways n 1 = n+1 := one_count n
    have step (k : Nat) : ways n k ≤ ways n (k+1) := by rw [increment];omega
    have up (k : Nat) : ways n 1 ≤ ways n (k+1) := by
      induction k with
      | zero => exact Nat.le_refl _
      | succ k ih => exact Nat.le_trans ih (step _)
    have bound : ways n 1 ≤ ways n 14 := up 13
    cases b with
    | zero => rw [Nat.pow_zero] at hb;omega
    | succ b => omega
  intro dv
  have bad := Nat.dvd_trans dv (fourteen_filter n b hb)
  have even : 2 ∣ 2^b := by
    cases b with
    | zero => omega
    | succ j => rw [Nat.pow_succ];exact Nat.dvd_mul_left _ _
  have ge := Nat.two_pow_pos b
  omega

end Window.Warning.Even

#print axioms Window.Warning.Even.common_pos
#print axioms Window.Warning.Even.all_from_tail
#print axioms Window.Warning.Even.forced
#print axioms Window.Warning.Even.scale_suffices
#print axioms Window.Warning.Even.scale_necessary
#print axioms Window.Warning.Even.affine_iff
#print axioms Window.Warning.Even.power_filter
#print axioms Window.Warning.Even.fourteen_affine
#print axioms Window.Warning.Even.fourteen_filter
#print axioms Window.Warning.Even.forced_odd
#print axioms Window.Warning.Even.odd_affine_iff
#print axioms Window.Warning.Even.fourteen_cap
