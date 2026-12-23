import TotalReading
import CountAgain
noncomputable section
namespace Window.BlockPrice
open Window.PowerGap Window.FactorGap Window.Beyond Finset Window.K Window.Warning Window.Center

set_option exponentiation.threshold 4096
variable {k n s b T : ℕ}

theorem Band.spare (r : Band s k n) :
    let L := n.log2+1
    let J := n/lastLimit L k s
    8192*2^s*(L*J)≤k := by
  let L := n.log2+1
  let Q := lastLimit L k s
  let P := firstLimit L k
  let A := 2^s
  have l := r.large
  have pk : 0<k := by omega
  have pa : 0<A := Nat.two_pow_pos _
  have eq : 512*(A*A)*(8192*A)=2^h s := by
    rw [h,pow_add,mul_comm 3 s,pow_mul]
    unfold A;ring
  apply Nat.le_of_mul_le_mul_left _ (show 0<A*A*k by positivity)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<512)
  calc
    _ = (512*(A*A)*(8192*A)*(L*k))*(n/Q) := by unfold A;ring
    _ ≤ (2^h s*(512*P))*(n/Q) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul eq.le r.cuts.2.2.1)
    _ = 512*(Q*(n/Q)) := by unfold Q lastLimit P;ring
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_div_le ..).trans
      (r.box.le.trans_eq (by unfold A;ring)))

theorem Band.cost (r : Band s k n) :
    let J := n/lastLimit (n.log2+1) k s
    128*(move (2^s)*(fall (2^s)+(22+3*s)*(2*J)))≤k := by
  let A := 2^s
  let J := n/lastLimit (n.log2+1) k s
  have depth := r.depth
  have first : 256*move A*fall A≤k := by
    calc
      _ = 2^(36+4*s) := by
        rw [fall,move,pow_add,mul_comm 4 s,pow_mul]
        unfold A;ring
      _ ≤ width s^84 := by
        rw [width,←pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := r.lower
  have tail : 256*move A*((22+3*s)*(2*J))≤k := by
    calc
      _ = 8192*A*((8*(22+3*s))*J) := by rw [move];ring
      _ ≤ 8192*A*((n.log2+1)*J) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ ≤ _ := r.spare
  change 128*(move A*(fall A+(22+3*s)*(2*J))) ≤ k
  rw [mul_add,mul_add]
  rw [mul_assoc] at first tail
  omega

theorem Band.outside (r : Band s k n) (ok : Later k n b) :
    let J := n/lastLimit (n.log2+1) k s
    128*(∑ j∈Icc 1 J,(n-b-j).divisors.card)≤10*k := by
  let L := n.log2+1
  let Q := lastLimit L k s
  let H := n.sqrt+1
  have past := r.past
  have pk := r.large
  have A := Nat.two_pow_pos s
  have bound : H≤2^s*k := Nat.sqrt_lt.mpr (by rw [←pow_two];exact r.box)
  have lead : n/Q<n-b := by
    have f : k≤Q := (le_trans (by omega : k≤5*k) r.cuts.1).trans
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    have g : n/Q≤n/k := Nat.div_le_div_left f (by omega)
    have := ok.has_room
    omega
  have bits : k/128<2^L := ((Nat.div_le_self ..).trans_lt
    ((by omega : k<n).trans Nat.lt_log2_self))
  have small : 128*(L*(n/Q))≤k :=
    (Nat.mul_le_mul_right _ (show 128≤8192*2^s by omega)).trans r.spare
  have high : fall (2^s)<2^(22+3*s) := by
    rw [show fall (2^s) = 2^(21+3*s) by rw [fall,move,pow_add,mul_comm 3 s,pow_mul];ring]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  exact slimmer lead small bits ((Nat.sub_le ..).trans (Nat.lt_succ_sqrt n).le)
    bound A (Nat.succ_pos _) (le_trans (by decide) pk) high r.cost

theorem Band.billable (r : Band s k n) (ok : Later k n b)
    (tau : ∀ m≤n,m.divisors.card≤T) :
    let L := n.log2+1
    512*(L*bill n k b (lastLimit L k s) (toll L T)) ≤ 41*(L*k) := by
  let L := n.log2+1
  let Q := lastLimit L k s
  let J := n/Q
  let D := toll L T
  have t : 128*(∑ j∈Icc 1 J,(n-b-j).divisors.card)≤10*k := r.outside ok
  have rest : (∑ j∈Icc 1 J,(n-b-j).divisors.card*(k/(D+1)/j)) ≤ T*(L*(k/(D+1))) := by
    have en : J<2^L := (Nat.div_le_self n _).trans_lt Nat.lt_log2_self
    apply le_trans _ (Nat.mul_le_mul_left T (harmonic en _))
    rw [mul_sum]
    exact sum_le_sum fun j _ => Nat.mul_le_mul_right _
      (tau _ ((Nat.sub_le ..).trans (Nat.sub_le ..)))
  have first := Nat.mul_le_mul_left L t
  rw [mul_left_comm L 128,mul_left_comm L 10] at first
  have current := Nat.mul_le_mul_left L rest
  have unit : 4*(L*(T*(L*(k/(D+1)))))≤k := last_fee _ _ _
  have spare : 128*k ≤ L*k := Nat.mul_le_mul_right _
    (le_trans (by decide) r.height.1)
  have e : bill n k b Q D = (∑ j∈Icc 1 J,(n-b-j).divisors.card*(k/(D+1)/j)) +
      ∑ j∈Icc 1 J,(n-b-j).divisors.card := by
    simp only [bill,D,J,Nat.mul_succ,sum_add_distrib]
  change 512*(L*bill n k b Q D) ≤ 41*(L*k)
  rw [e,mul_add L];omega

end Window.BlockPrice
