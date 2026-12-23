import Paired

noncomputable section
namespace Stripes.Lift
open Polynomial

namespace Pair
variable {P R : ℤ[X]} {h t ε : ℕ}

theorem times (p : Pair P h ε) (g : Layer R t 0) : Pair (P*R) (h+t) ε := by
  constructor
  · exact p.top.mul g
  · rw [disk_mul,add_right_comm h t ε]
    exact p.left.mul (under_zero g 0 1)
  · rw [disk_mul]
    exact p.right.mul (under_zero g 1 1)

theorem high (p : Pair P h ε) (digit : ε ≤ 1) (extra : C ((2:ℤ)^(h+2)) ∣ R) :
    Pair (P+R) h ε := by
  have hi := dvd_trans (_root_.map_dvd C (pow_dvd_pow (2:ℤ) (by omega : h+1 ≤ h+2))) extra
  have lo := dvd_trans (_root_.map_dvd C (pow_dvd_pow (2:ℤ) (by omega : h+ε+1 ≤ h+2))) extra
  constructor
  · exact p.top.add_high hi
  · rw [disk_add]
    exact p.left.add_high (under_dvd lo 0 1)
  · rw [disk_add]
    exact p.right.add_high (under_dvd hi 1 1)

theorem cancel {x : ℤ} (ord : OrderTwo t x) (p : Pair (C x*P) (t+h) ε) :
    Pair P h ε := by
  have fixed (a : ℕ) : onDisk a 1 (C x*P) = C x*onDisk a 1 P := by simp [onDisk]
  refine ⟨unscale ord p.top,unscale ord ?_,unscale ord ?_⟩
  · rw [← fixed,← add_assoc];exact p.left
  · rw [← fixed];exact p.right

end Pair

variable {r t d μ ε k : ℕ}

theorem Site.leading (site : Site r t d μ ε k) :
    Pair (model r d k (indices r)) (2*(t+L r)+μ) ε := by
  apply quad_pair site.digit
  · rw [pow_two,add_assoc _ μ ε,two_mul]
    exact (site.order_Q.mul site.order_Q).mul site.constant
  · rw [show 2*(t+L r)+μ+ε = t+L r+(t+L r+μ+ε) by omega]
    exact site.order_Q.mul site.linear
  · exact site.square.neg

theorem Site.paired (site : Site r t d μ ε k) :
    Pair (onDisk (A r) d (segment k (2*A r))) (t+L r+μ) ε := by
  have double : OrderTwo (2*(t+L r)) (Q r (indices r)^2) := by
    rw [two_mul,pow_two]
    exact site.order_Q.mul site.order_Q
  apply Pair.cancel double
  rw [clear_identity,show 2*(t+L r)+(t+L r+μ) = 3*(t+L r)+μ by omega]
  have h := site.leading.times site.product
  rw [show 2*(t+L r)+μ+(t+L r) = 3*(t+L r)+μ by omega] at h
  exact h.high site.digit site.error

theorem Site.base_price (site : Site r t d μ ε k) :
    C ((2:ℤ)^(d+(t+L r))) ∣ onDisk (A r) d (base (2*A r)) := by
  rw [center_base,pow_add,C_mul,stepX]
  exact mul_dvd_mul (dvd_mul_right _ _) site.product.divides

/-- Every later pole contributes equal degree to the parent and the
    children together. Thus the local drop is exactly two at full k. -/
theorem Site.loss_two (site : Site r t d μ ε k) :
    loss (segment k k) (A r) d = 2 := by
  obtain ⟨P,L₀,R₀⟩ := site.paired
  have low := site.base_price
  have left := under_dvd low 0 1
  have right := under_dvd low 1 1
  simp only [nesting,mul_zero,add_zero,mul_one] at L₀ R₀ left right
  have le := site.tail
  have bit := site.digit
  have ok : Ready k (A r) d (2*A r) :=
    ⟨t+L r+μ,_,by rw [P.degree];exact P,low,by omega⟩
  have ll : Ready k (A r) (d+1) (2*A r) :=
    ⟨t+L r+μ+ε,_,by rw [L₀.degree];exact L₀,left,by omega⟩
  have rr : Ready k (A r+2^d) (d+1) (2*A r) :=
    ⟨t+L r+μ,_,by rw [R₀.degree];exact R₀,right,by omega⟩
  rw [exact_loss site.within ok ll rr,loss,P.degree,L₀.degree,R₀.degree]

/-- For any r starting bits (r at least five), some whole subclass
    preserves them and forces a two-degree loss deeper than r. -/
theorem force {r b : ℕ} (start : 5 ≤ r) (small : b < 2^r) :
    ∃ p R d : ℕ, r < p ∧ R < 2^p ∧ r < d ∧ A r < 2^d ∧
      ∀ k : ℕ, k%2^p = R → k%2^r = b ∧ loss (segment k k) (A r) d = 2 := by
  obtain ⟨p,R,t,D,m,e,le,bound,c⟩ := site_exists start small
  have witness := (c R (Nat.mod_eq_of_lt bound)).2
  exact ⟨p,R,D,le,bound,witness.deep,witness.within,fun k hk =>
    ⟨(c k hk).1,(c k hk).2.loss_two⟩⟩

end Stripes.Lift
