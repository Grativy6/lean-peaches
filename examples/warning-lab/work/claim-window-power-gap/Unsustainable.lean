import FinalBand
import ChargeOnce
noncomputable section
namespace Window.PowerGap
open Window.FactorGap Window.Beyond Finset Window.K Window.Warning Window.Center

set_option exponentiation.threshold 9000
variable {s k n T b : ℕ}

theorem Run.repeat_bound (r : Run s k n) : 128^3*n≤k^3 := by
  let C := breadth s
  have pc : 256≤C := ample s
  have paid : 128^3*C^2≤k := by
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 128≤C) 3)).trans
      (by rw [←pow_add];exact (Nat.pow_le_pow_right (by omega : 0<C)
        (by decide : 3+2≤1024)).trans r.lower)
  calc
    _ ≤ 128^3*(C^2*k^2) := Nat.mul_le_mul_left _ r.scale
    _ = 128^3*C^2*k^2 := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ paid).trans_eq (by ring)

theorem Run.toll_bound (r : Run s k n) (ct : T^5≤29^5*n) :
    triangle (toll (n.log2+1) T) ≤ k := by
  apply le_trans (small_triangle _)
  let C := breadth s
  let L := n.log2+1
  have high : 256≤C := ample s
  have pc : 0<C := by omega
  have cap : L≤C^3 := r.bit_length.2
  have room : T^5≤ C^5*(C^2*k^2) :=
    ct.trans (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) r.scale)
  apply (Nat.pow_le_pow_iff_left (by decide : 5≠0)).mp
  calc
    _ = 4^10 * L^20 * (T^5)^2 := by unfold toll L;ring
    _ ≤ C^10*(C^3)^20*(C^5*(C^2*k^2))^2 := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left cap _))
      (Nat.pow_le_pow_left room _)
    _ = C^84*k^4 := by ring
    _ ≤ _ := (Nat.mul_le_mul_right (k^4)
      ((Nat.pow_le_pow_right pc (by decide : 84≤1024)).trans r.lower)).trans_eq (by ring)

theorem Run.pressure (r : Run s k n) (ok : Later k n b) :
    ∃ a, n.choose k≤2^a ∧ 512*a≤229*((n.log2+1)*k) := by
  let L := n.log2+1
  let P := firstLimit L k
  let Q := lastLimit L k (bands s)
  obtain ⟨T,ct,tau⟩ := available n
  let D := toll L T
  let mid := (middleBand n k P (2^(bands s))).card
  let far := bill n k b Q D
  have bound := Window.PowerGap.cap ok r.cut.1 (Nat.two_pow_pos (bands s)) D
    r.repeat_bound Nat.lt_log2_self
  have low : 256*P≤L*k := r.cut.2.1
  have e : 512*triangle D ≤ L*k :=
    Nat.mul_le_mul (le_trans (by decide) r.bit_length.1) (r.toll_bound ct)
  have m : 3*mid≤k := r.middle
  have f : 512*(L*far)≤41*(L*k) := r.billable ok tau
  have inside := Nat.mul_le_mul_left L m
  rw [mul_left_comm L 3] at inside
  have rep := Nat.mul_le_mul_left L (Nat.mul_div_le k 128)
  rw [mul_left_comm L 128] at rep
  refine ⟨_,bound,?_⟩
  change 512*(L*(k/128)+2*P*2+L*mid+(triangle D*2+L*far))≤229*(L*k)
  omega

theorem Run.impossible (r : Run s k n) (ok : Later k n b) : False := by
  have past := r.past
  have big := r.large
  have sc := use_scale n (by omega)
  have upper : k<16*(n.sqrt+1) := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp
    exact (r.prior.trans_le (Nat.mul_le_mul_left _ sc.cover)).trans_eq (by ring)
  have len := r.bit_length.1
  have cap : k≤56*((n.log2+1)*(n.sqrt+1)) := by
    have := Nat.mul_le_mul_right (n.sqrt+1) len;omega
  obtain ⟨a,pa,cost⟩ := r.pressure ok
  have need := distant (sc.wide len cap) pa
  have u := Nat.mul_le_mul_right k
    (show 229*(n.log2+1)+1≤512*(29*(n.log2+1)/64+3) by omega)
  rw [add_mul,one_mul,mul_assoc,mul_assoc] at u
  omega

end Window.PowerGap
