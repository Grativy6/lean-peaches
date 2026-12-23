import BandSize
noncomputable section
namespace Window.BlockPrice
open Window.PowerGap Window.FactorGap Window.Beyond Finset Window.K Window.Warning Window.Center

set_option exponentiation.threshold 4096
variable {s k n : ℕ}

theorem Band.horizon (r : Band s k n) :
    4*lastLimit (n.log2+1) k s≤width s^4*k := by
  unfold lastLimit
  rw [mul_left_comm,third]
  exact (Nat.mul_le_mul_right _ r.cuts.2.2.2).trans_eq (by ring)

theorem Band.first_room (r : Band s k n) :
    k ≤ width s^5 * first n (firstLimit (n.log2+1) k) (h s) := by
  let C := width s
  let Q := lastLimit (n.log2+1) k s
  let X := n/Q
  have base : 256≤C := built _
  have pc : 0<C := by omega
  have pk := (pow_pos pc _).trans_le r.lower
  have lo := r.cuts.1
  have pp : 0<firstLimit (n.log2+1) k := by omega
  have pos : 0<Q := Nat.mul_pos pp (Nat.two_pow_pos _)
  have gt : n<(X+1)*Q := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  have lim : k < (64*(X+1))*C^4 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=k)
    rw [←pow_two k]
    calc
      _ < 256*n := r.prior
      _ ≤ 64*(X+1)*(4*Q) := (Nat.mul_le_mul_left _ gt.le).trans_eq (by ring)
      _ ≤ _ := (Nat.mul_le_mul_left _ r.horizon).trans_eq (by unfold C;ring)
  have live : 0<X := by
    by_contra! stop
    rw [Nat.eq_zero_of_le_zero stop,zero_add,mul_one] at lim
    apply lim.not_ge
    exact (Nat.mul_le_mul_right _ (show 64≤C by omega)).trans
      (by rw [←pow_succ'];exact (Nat.pow_le_pow_right pc (by decide : 4+1≤84)).trans r.lower)
  have next : 64*(X+1)≤C*X := le_trans (show 64*(X+1) ≤ 128*X by omega)
    (Nat.mul_le_mul_right _ (by omega))
  exact lim.le.trans ((Nat.mul_le_mul_right _ next).trans_eq (by change C*X*C^4=C^5*X;ring))

theorem Band.last_room (r : Band s k n) :
    262144*last n (firstLimit (n.log2+1) k) ≤ width s^2*k := by
  let P := firstLimit (n.log2+1) k
  have top := r.large
  have pk : 0<k := by omega
  have five : 5*k≤P := r.cuts.1
  have lim : 5*(n/P) ≤ (2^s)^2*k := by
    apply Nat.le_of_mul_le_mul_right _ pk
    calc
      _ = 5*k*(n/P) := by ring
      _ ≤ P*(n/P) := Nat.mul_le_mul_right _ five
      _ ≤ _ := (Nat.mul_div_le ..).trans (r.box.le.trans_eq (by ring))
  have more := Nat.le_mul_of_pos_left k (pow_pos (Nat.two_pow_pos s) 2)
  change 262144*(n/P+1) ≤ width s^2*k
  rw [scale,mul_pow,mul_assoc]
  omega

theorem Band.ceiling (r : Band s k n) :
    lastLimit (n.log2+1) k s ≤ 2^(5*(n.log2+1)/8) := by
  let L := n.log2+1
  have depth : 168*(s+8)<8+L := r.depth
  have cheap : lastLimit (n.log2+1) k s ≤ width s^4*k :=
    (Nat.le_mul_of_pos_left _ (by decide : 0<4)).trans r.horizon
  apply cheap.trans
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  have prior : k^2<2^(8+L) := by
    rw [pow_add]
    exact r.prior.trans_le (Nat.mul_le_mul_left _ (Nat.lt_log2_self.le))
  calc
    _ = 2^((s+8)*8)*k^2 := by rw [width,mul_pow,←pow_mul,←pow_mul]
    _ ≤ 2^((s+8)*8)*2^(8+L) := Nat.mul_le_mul_left _ prior.le
    _ ≤ _ := by
      rw [←pow_add,←pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      change (s+8)*8+(8+L)≤(5*L/8)*2
      omega

end Window.BlockPrice
