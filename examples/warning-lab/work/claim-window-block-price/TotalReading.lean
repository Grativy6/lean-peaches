import SweepScale
noncomputable section
namespace Window.BlockPrice
open Window.PowerGap Window.FactorGap Window.Beyond Finset Window.K Window.Warning Window.Center

variable {s k n N d X Y : ℕ}

theorem fits (base : width s^84≤k) (le : k≤width s^5*X)
    (hi : 262144*Y≤width s^2*k) (floor : k^2≤512*N) (top : N≤width s^2*k^2)
    (pd : 0<d) (low : d≤width s^18) :
    Panel N d (capQ s) (capQ s+1) X Y (capA s) := by
  have pc := built s
  let C := width s
  change 256≤C at pc
  have p : 0<C := by omega
  have pk := (pow_pos p _).trans_le base
  have pn : 0<N := by
    by_contra! bad;have := pow_pos pk 2;omega
  have px : 0<X := by
    by_contra! stop;rw [Nat.eq_zero_of_le_zero stop,mul_zero] at le;omega
  have q : 1<capQ s := by
    have := pow_pos p 22;change 1<4*C^22;omega
  refine ⟨px,pd,q,?_,?_,?_⟩
  · apply le_trans _ (Nat.le_mul_of_pos_left _ pd)
    apply Nat.le_of_mul_le_mul_left _ (pow_pos p 15)
    calc
      _ ≤ C^15*((4*C^22)^3*(C^2*k^2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ top)
      _ = 64*C^83*k^2 := by ring
      _ ≤ k*k^2 := by
        apply Nat.mul_le_mul_right
        exact (Nat.mul_le_mul_right _ (by omega : 64≤C)).trans
          (by rw [←pow_succ'];exact base)
      _ = k^3 := by ring
      _ ≤ (C^5*X)^3 := Nat.pow_le_pow_left le _
      _ = _ := by ring
  · have y : 256*Y≤C^2*k := le_trans (Nat.mul_le_mul_right _
        (by decide : 256≤262144)) hi
    apply Nat.lt_of_mul_lt_mul_left (a:=256^2)
    calc
      _ = d*(256*Y)^2 := by ring
      _ ≤ C^18*(C^2*k)^2 := Nat.mul_le_mul low (Nat.pow_le_pow_left y _)
      _ = C^22*k^2 := by ring
      _ ≤ C^22*(512*N) := Nat.mul_le_mul_left _ floor
      _ = 512*(C^22*N) := by ring
      _ < (256^2*4)*(C^22*N) := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      _ = _ := by unfold capQ C;ring
  · have hiB : capQ s+1≤C^23 := by
      have g := Nat.mul_le_mul_right (C^22) (show 5≤C by omega)
      rw [←pow_succ',show (22:ℕ)+1=23 from rfl] at g
      have := pow_pos p 22;change 4*C^22+1≤_;omega
    calc
      _ ≤ C^23*(C^2*(C^5*X)^2) := Nat.mul_le_mul hiB
        (top.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)))
      _ = C^35*X^2 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right p (by decide : 35≤36))
        (Nat.le_mul_of_pos_left _ pd)

theorem Band.direct (r : Band s k n) (low : n-k≤N) (high : N≤n)
    (pd : 0<d) (small : d≤width s^18) :
    let P := firstLimit (n.log2+1) k
    stable N d (first n P (h s)) (last n P) (error s) k := by
  let P := firstLimit (n.log2+1) k
  have bottom : k^2≤512*N := by have := r.prior;have := r.past;omega
  have frame := fits r.lower r.first_room r.last_room bottom (high.trans r.scale_limit) pd small
  have pk : 0<P := by
    have t : 5*k≤P := r.cuts.1
    have := r.large;omega
  have order : first n P (h s) ≤ last n P :=
    (Nat.div_le_div_left (Nat.le_mul_of_pos_right P (Nat.two_pow_pos _)) pk).trans (Nat.le_succ _)
  exact Window.BlockPrice.enough frame order (allowance s).1 (allowance s).2
    (funded r.lower r.last_room)

theorem Band.mid (r : Band s k n) :
    2*(middleBand n k (firstLimit (n.log2+1) k) (2^h s)).card ≤ k := by
  have past := r.past
  have f := r.cuts.1
  have z := built s
  have small := (Nat.pow_le_pow_right (by omega : 0<width s)
    (by decide : 9≤84)).trans r.lower
  have px : 0<first n (firstLimit (n.log2+1) k) (h s) := by
    by_contra! bad
    have start := r.first_room
    rw [Nat.eq_zero_of_le_zero bad,mul_zero] at start
    have := r.large;omega
  apply Sieve.middle_quote (by omega) (by omega) (by omega : width s^9≤_) px _ (tag s)
  intro d pd size
  have de : d≤width s^18 := by rwa [←pow_mul] at size
  exact ⟨r.direct (Nat.sub_le ..) le_rfl pd de,r.direct le_rfl (Nat.sub_le ..) pd de⟩

end Window.BlockPrice
