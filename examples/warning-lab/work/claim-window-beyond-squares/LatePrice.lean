import Scales
noncomputable section
namespace Window.Beyond
open Window.FactorGap Finset Window.K Window.Warning Window.Center

variable {k n b h q L A H T : ℕ}

theorem Budget.long_cost (z : Budget A h q L) (sc : Scale n L H)
    (small : H≤A*k) (ok : Later k n b) (wide : 128≤k)
    (tau : ∀ m≤n,m.divisors.card≤T) :
    512*(L*bill n k b (cutoff L k h) (toll L T)) ≤ 41*(L*k) := by
  let Q := cutoff L k h
  let J := n/Q
  let D := toll L T
  have past := ok.past
  have pk : 0<k := by omega
  have len := z.size
  have cut : k≤Q := (z.first k).1.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have lead : J<n-b := by
    have : J≤n/k := Nat.div_le_div_left cut pk
    have := ok.has_room;omega
  have raw := sc.cover.trans (Nat.mul_le_mul small small)
  have lh : k/128<2^L :=
    ((Nat.div_le_self k 128).trans (by omega : k≤n)).trans_lt sc.bits
  have t := district lead (z.long_quotients pk raw) lh
    ((Nat.sub_le n b).trans sc.cover) small z.pos (by omega) wide z.shapes
  have rest : (∑ j∈Icc 1 J,(n-b-j).divisors.card*(k/(D+1)/j)) ≤ T*(L*(k/(D+1))) := by
    have en : J<2^L := (Nat.div_le_self n _).trans_lt sc.bits
    apply le_trans _ (Nat.mul_le_mul_left T (harmonic en _))
    rw [mul_sum]
    exact sum_le_sum fun j _ => Nat.mul_le_mul_right _
      (tau _ ((Nat.sub_le ..).trans (Nat.sub_le ..)))
  have first := Nat.mul_le_mul_left L t
  rw [mul_left_comm L 128,mul_left_comm L 10] at first
  have current := Nat.mul_le_mul_left L rest
  have unit : 4*(L*(T*(L*(k/(D+1)))))≤k := last_fee _ _ _
  have spare : 128*k ≤ L*k := Nat.mul_le_mul_right _ (by omega)
  have e : bill n k b Q D = (∑ j∈Icc 1 J,(n-b-j).divisors.card*(k/(D+1)/j)) +
      ∑ j∈Icc 1 J,(n-b-j).divisors.card := by
    simp only [bill,D,J,Nat.mul_succ,sum_add_distrib]
  change 512*(L*bill n k b Q D) ≤ _
  rw [e,mul_add L]
  change 128*(∑ j∈Icc 1 J,(n-b-j).divisors.card)≤_ at t
  omega

theorem repeat_limit (small : n≤(A*k)*(A*k)) (abundant : 128^3*(A*A)≤k) :
    128^3*n≤k^3 := by
  calc
    _ ≤ 128^3*((A*k)*(A*k)) := Nat.mul_le_mul_left _ small
    _ = 128^3*(A*A)*(k*k) := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ abundant).trans_eq (by ring)

theorem Budget.coefficient (z : Budget A h q L) (sc : Scale n L H)
    (small : H≤A*k) (ok : Later k n b) (qk : q≤k) (wide : 128≤k)
    (abundant : 128^3*(A*A)≤k) :
    ∃ a, n.choose k≤2^a ∧ 512*a ≤ 229*(L*k) := by
  obtain ⟨T,ct,tau⟩ := available n
  let D := toll L T
  let P := firstCut L k
  let Q := cutoff L k h
  let mid := (middleBand n k P (2^h)).card
  let far := bill n k b Q D
  have raw := sc.cover.trans (Nat.mul_le_mul small small)
  have bound := split_bound ok (z.first k).1 (Nat.two_pow_pos h) D
    (repeat_limit raw abundant) sc.bits
  have low : 64*P≤L*k := (z.first k).2.1
  have e : 128*triangle D ≤ L*k := (Nat.mul_le_mul_left 128
    ((small_triangle D).trans (pay_long sc z.size ct))).trans (z.has_height small)
  have m : 10*mid≤k := z.middle (by omega) qk raw
  have f : 512*(L*far)≤41*(L*k) := z.long_cost sc small ok wide tau
  have inside := Nat.mul_le_mul_left L m
  rw [mul_left_comm L 10] at inside
  have rep := Nat.mul_le_mul_left L (Nat.mul_div_le k 128)
  rw [mul_left_comm L 128] at rep
  refine ⟨_,bound,?_⟩
  change 512*(L*(k/128)+2*(2*P+triangle D+L*(mid+far)))≤_
  rw [mul_add L mid]
  omega

end Window.Beyond
