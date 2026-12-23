import NewPairs
noncomputable section
namespace Window.Roots
open Window.Settling Window.FiniteHits Window.Slots Window.Difference Polynomial

-- The earlier far-row lemma for nonzero integer polynomials applies at
-- the new width. It rules out a coincident zero of value and slope.
theorem short_wr {P Q : ℤ[X]} {k x : ℕ} (lo : bound k≤x.log2)
    (p : Box P (13*k) (2^shortBits k)) (q : Box Q (13*k) (2^shortBits k))
    (ne : wr P Q ≠ 0) : (wr P Q).eval (x:ℤ) ≠ 0 := by
  let h := wrBits (13*k) (shortBits k)
  by_cases pos : 0<(wr P Q).natDegree
  · have le : 2*(13*k) ≤ 2^h := by
      rw [two_mul]
      apply Nat.lt_two_pow_self.le.trans
      apply Nat.pow_le_pow_right (by decide)
      have a : 13*k≤samples (13*k) := by rw [sample_eq];omega
      unfold h wrBits
      omega
    have lx : h+2≤x.log2 := (max_le_iff.mp (max_le_iff.mp lo).2).2
    have px : x≠0 := by intro e;rw [e] at lx;change h+2≤0 at lx;omega
    have low := (Nat.le_log2 px).mp lx
    have maxd : (wr P Q).natDegree≤2*(13*k) := by
      rw [two_mul]
      exact (wr_degree _ _).trans (Nat.add_le_add p.deg q.deg)
    have r := far_larger pos maxd le low (wr_size p q)
    exact Int.natAbs_pos.mp (Nat.zero_le _ |>.trans_lt r)
  · have eq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (by omega :
      (wr P Q).natDegree≤0))
    intro zero
    rw [eq,eval_C] at zero
    exact ne (eq.trans (by rw [zero,map_zero]))

theorem short_survivor {k x y : ℕ} {T : Type} [CommRing T] [IsDomain T] [CharZero T]
    {s : Finset T} {A B : ℤ[X]} (hk : 16≤k)
    (zeros : Zeros (cleared k) s) (full : s.card=k)
    (diag : Diagonal (cleared k) 20 A B) (ne : A≠0 ∨ B≠0)
    (p : Box A (13*k) (2^shortBits k)) (q : Box B (13*k) (2^shortBits k))
    (lo : bound k≤x.log2) :
    ∃ j ≤ 1, (hasseDeriv j (A+C (y:ℤ)*B)).eval (x:ℤ) ≠ 0 := by
  have w := wr_ne zeros diag ne p.deg q.deg (by rw [full];omega)
  by_contra! h
  have zero := h 0 (by decide)
  have one := h 1 le_rfl
  rw [hasseDeriv_zero'] at zero
  rw [hasseDeriv_one'] at one
  apply short_wr lo p q w
  rw [←wr_translate _ _ (y:ℤ),wr,eval_sub,eval_mul,eval_mul,one,zero,zero_mul,zero_mul,sub_self]


theorem small_overhead {k u : ℕ} (lo : bound k≤u) :
    3*(13*k)+shortBits k+1≤u := by
  have lim := (max_le_iff.mp (max_le_iff.mp lo).2).2
  have a : 13*k ≤ samples (13*k) := by rw [sample_eq];omega
  unfold wrBits at lim
  omega

theorem pay_fixed {k u : ℕ} (lo : bound k≤u) : cost k≤u := by
  have a := (max_le_iff.mp lo).1
  unfold threshold at a
  rw [sample_eq] at a
  omega

theorem near_bill {k u v : ℕ} (hk : 16≤k) (lo : bound k≤u)
    (lower : (k-1)*u ≤ v) (upper : v < 4*k*u) :
    let b := 13*k*(u+3)+shortBits k+(v+1)+1
    b + cost k ≤ k*v ∧ b ≤ (k-1)*u*19 := by
  intro b
  have pay := small_overhead lo
  have cost : cost k≤u := pay_fixed lo
  have ke : (k-1)*u+u=k*u := by
    rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  have first := Nat.mul_le_mul_left (k-1) lower
  have a : (k-1)*(k-1) ≥ 13*k+3 := by
    have e : k-1+1=k := by omega
    nlinarith
  have f := Nat.mul_le_mul_right u a
  have kv : (k-1)*v+v=k*v := by
    rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  have g := Nat.mul_le_mul_right u hk
  unfold b
  constructor
  · nlinarith only [pay,cost,first,f,kv]
  · nlinarith only [pay,upper,ke,g]

theorem far_price {k u : ℕ} (hk : 16≤k) (lo : bound k≤u) :
    3*(16*k+1)+longBits k < (5*k-30)*u := by
  have b : 2*((perStep k+2)*(16*k+2)+2+3) ≤ 3*shortPrice k := by
    unfold shortPrice
    have g := Nat.mul_le_mul_left (perStep k+2) (by omega : 2*(16*k+2)+2 ≤ 3*(13*k+1))
    nlinarith
  have p : 0<shortPrice k := by unfold shortPrice;positivity
  have c := Nat.mul_le_mul_left (16*k+1) b
  have d := Nat.mul_le_mul_right (shortPrice k) (by omega : 3*(16*k+1)+4≤2*(5*k-30)*8)
  have e := Nat.mul_le_mul_left (5*k-30) (max_le_iff.mp (max_le_iff.mp lo).2).1
  unfold longBits
  nlinarith only [c,d,p,e]

theorem far_bill {k t u v : ℕ} (hk : 16≤k) (lo : bound k≤u)
    (pt : 0<t) (floor : 21*t*u≤v) (up : v+1≤28*t*u) :
    let b := (16*k+1)*t*(u+3)+longBits k*t+(v+1)+1
    b + cost k ≤ k*v ∧ b ≤ (k-1)*u*(23*t) := by
  intro b
  have sum := Nat.mul_lt_mul_of_pos_right (far_price hk lo) pt
  have eq := Nat.mul_le_mul_right (t*u) (by omega : 5*k-30+1+(16*k+1)+28≤21*k)
  have more : b+t*u ≤ 21*k*t*u := by
    unfold b
    nlinarith only [sum,up,eq]
  have fee : cost k ≤ u := pay_fixed lo
  have g := Nat.le_mul_of_pos_left u pt
  have e := Nat.mul_le_mul_left k floor
  have c := Nat.mul_le_mul_right (t*u) (by omega : 21*k≤(k-1)*23)
  constructor
  · nlinarith only [more,fee,g,e]
  · nlinarith only [more,c,Nat.zero_le (t*u)]

end Window.Roots
