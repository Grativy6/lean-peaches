import RowsAtScale
noncomputable section
namespace Window.PowerGap
open Window.FactorGap Window.Beyond Finset Window.K Window.Warning Window.Center

set_option exponentiation.threshold 9000
variable {s k n T b : ℕ}

def allowance (s : ℕ) := 2*move (2^s)*fall (2^s)

theorem exact_allowance (s : ℕ) :
    65536*allowance s*((2^s)*(2^s))≤2^bands s := by
  calc
    _ = (2:ℕ)^(45+6*s) := by
      rw [allowance,fall,move,pow_add,mul_comm 6 s,pow_mul];ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold bands;omega)

theorem Run.spare (r : Run s k n) :
    let L := n.log2+1
    let Q := lastLimit L k (bands s)
    128*((allowance s*L)*(n/Q))≤k := by
  have l := r.large
  have pk : 0<k := by omega
  dsimp only
  let L := n.log2+1
  let P := firstLimit L k
  let Q := lastLimit L k (bands s)
  let A := 2^s
  have p : 0<A := Nat.two_pow_pos _
  apply Nat.le_of_mul_le_mul_left _ (show 0<A*A*k by positivity)
  apply Nat.le_of_mul_le_mul_left _ (show 0<512 by decide)
  calc
    _ = (65536*allowance s*(A*A)*(L*k))*(n/Q) := by ring
    _ ≤ (2^bands s*(512*P))*(n/Q) := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (exact_allowance s) r.cut.2.2)
    _ = 512*(Q*(n/Q)) := by unfold Q lastLimit P;ring
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_div_le ..).trans
      (r.box.le.trans_eq (by unfold A;ring)))

theorem Run.outside (r : Run s k n) (ok : Later k n b) :
    let L := n.log2+1
    let J := n/(lastLimit L k (bands s))
    128*(∑ j∈Icc 1 J,(n-b-j).divisors.card)≤10*k := by
  let L := n.log2+1
  let Q := lastLimit L k (bands s)
  let H := n.sqrt+1
  let W := allowance s*L
  have past := r.past
  have pk := r.large
  have A := Nat.two_pow_pos s
  have tall : 512≤L := r.bit_length.1
  have pw : 0<allowance s := by unfold allowance fall move;positivity
  have more : L≤W := Nat.le_mul_of_pos_left _ pw
  have h : H≤2^s*k := Nat.sqrt_lt.mpr (by rw [←pow_two];exact r.box)
  have lead : n/Q<n-b := by
    have f : k≤Q := r.cut.1.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    have g : n/Q≤n/k := Nat.div_le_div_left f (by omega)
    have := ok.has_room
    omega
  have bits : k/128<2^W :=
    ((Nat.div_le_self ..).trans_lt
      ((by omega : k<n).trans Nat.lt_log2_self)).trans_le (Nat.pow_le_pow_right (by decide) more)
  exact district lead r.spare bits ((Nat.sub_le ..).trans (Nat.lt_succ_sqrt n).le)
    h A (Nat.mul_pos pw (by omega : 0<L)) (le_trans (by decide) pk) (Nat.le_mul_of_pos_right _ (by omega : 0<L))

theorem Run.billable (r : Run s k n) (ok : Later k n b)
    (tau : ∀ m≤n,m.divisors.card≤T) :
    let L := n.log2+1
    512*(L*bill n k b (lastLimit L k (bands s)) (toll L T)) ≤ 41*(L*k) := by
  let L := n.log2+1
  let Q := lastLimit L k (bands s)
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
    (le_trans (by decide) r.bit_length.1)
  have e : bill n k b Q D = (∑ j∈Icc 1 J,(n-b-j).divisors.card*(k/(D+1)/j)) +
      ∑ j∈Icc 1 J,(n-b-j).divisors.card := by
    simp only [bill,D,J,Nat.mul_succ,sum_add_distrib]
  change 512*(L*bill n k b Q D) ≤ 41*(L*k)
  rw [e,mul_add L];omega

end Window.PowerGap
