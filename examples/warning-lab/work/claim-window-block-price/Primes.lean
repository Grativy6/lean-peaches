import Score
import MiddlePrice
noncomputable section
namespace Window.BlockPrice.Sieve
open Window.PowerGap Window.Beyond Finset ArithmeticFunction
open Window.Beyond.Filtering (muQ collapse common)

open Window.FactorGap
variable {n k P j h R z X Y E : ℕ}

theorem one_cluster {s : Finset ℕ} (pz : 0<z) (spec : ∀ p∈s,
    p.Prime ∧ z<p ∧ n/p=j ∧ n%p<k) (pj : 0<j) :
    (s.card:ℚ)*(amount z)^2 ≤ ∑ p∈Ioc ((n-k)/j) (n/j),probe z p^2 := by
  have sub : s⊆Ioc ((n-k)/j) (n/j) := by
    intro p hp
    obtain ⟨pr,_,eq,r⟩ := spec _ hp
    have u := Nat.mod_add_div n p
    rw [eq] at u
    have v := Nat.mul_pos pr.pos pj
    exact mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul pj).mpr (by omega),
      (Nat.le_div_iff_mul_le pj).mpr (by omega)⟩
  have v : (∑ p∈s,probe z p^2)=(s.card:ℚ)*amount z^2 := by
    have e := sum_congr (s₁:=s) rfl (fun p hp =>
      congrArg (·^2) (on_prime (spec p hp).1 (spec p hp).2.1 pz))
    rw [sum_const,nsmul_eq_mul] at e
    exact e
  rw [←v]
  exact sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _

theorem priced_family {s : Finset ℕ}
    (cut : k≤n) (px : 0<X) (tag : Ticket z E R)
    (spec : ∀ p∈s, p.Prime ∧ z<p ∧ n/p∈Ico X Y ∧ n%p<k)
    (reg : regular n k X Y z E) :
    (R:ℚ)*(s.card:ℚ) ≤ ideal k X Y+k := by
  have maps : Set.MapsTo (n/·) (↑s) ↑(Ico X Y) := fun _ hp => (spec _ hp).2.2.1
  have fee : (s.card:ℚ)*amount z^2 ≤ blockScore n k X Y z := by
    rw [card_eq_sum_card_fiberwise maps,Nat.cast_sum,sum_mul,blockScore]
    apply sum_le_sum
    intro j hj
    apply one_cluster tag.sieve _ (px.trans_le (mem_Ico.mp hj).1)
    intro p hp
    obtain ⟨a,e⟩ := mem_filter.mp hp
    exact ⟨(spec p a).1,(spec p a).2.1,e,(spec p a).2.2.2⟩
  have paid : (R:ℚ) ≤ amount z := tag.enough
  have big : (1:ℚ)≤amount z := le_trans (by exact_mod_cast tag.level) paid
  apply le_of_mul_le_mul_right _ (lt_of_lt_of_le zero_lt_one big)
  rw [add_mul]
  calc
    _ ≤ (s.card:ℚ)*amount z^2 := by rw [mul_comm (R:ℚ),mul_assoc,pow_two];gcongr
    _ ≤ _ := fee.trans ((affordable cut px tag reg).trans
      (add_le_add_right (le_mul_of_one_le_right (Nat.cast_nonneg _) big) _))

theorem middle_quote (kn : k≤n) (kp : k≤P) (small : z≤P) (start : 0<first n P h)
    (reg : regular n k (first n P h) (last n P) z E)
    (tag : Ticket z E (2*(h+2))) :
    2*(middleBand n k P (2^h)).card ≤ k := by
  have spec (p) (hp : p∈middleBand n k P (2^h)) :
      p.Prime ∧ z<p ∧ n/p∈Ico (first n P h) (last n P) ∧ n%p<k := by
    obtain ⟨a,b,c⟩ := mem_filter.mp hp
    obtain ⟨pp,dv,_⟩ := Nat.mem_primeFactors.mp a
    exact ⟨pp,small.trans_lt b,mem_Ico.mpr ⟨Nat.div_le_div_left c pp.pos,
      Nat.lt_succ_of_le (Nat.div_le_div_left b.le (tag.sieve.trans_le small))⟩,
      small_remainder pp (kp.trans_lt b) dv⟩
  have le := priced_family kn start tag spec reg
  let r := first n P h
  have endpt : last n P≤r*2^(h+1) := by
    have e : n/P < (r+1)*2^h := by
      rw [←Nat.div_lt_iff_lt_mul (Nat.two_pow_pos h),Nat.div_div_eq_div_mul]
      exact Nat.lt_succ_self _
    have c : r+1≤r*2 := by change 0<r at start;omega
    exact (Nat.succ_le_of_lt e).trans
      ((Nat.mul_le_mul_right _ c).trans_eq (by rw [mul_assoc,pow_succ']))
  have price : ideal k r (last n P)≤((h+1:ℕ):ℚ)*k := by
    exact (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right endpt)
      (fun _ _ _ => by positivity)).trans (ideal_dyadic k r _ start)
  have bound := le.trans (add_le_add_left price _)
  have nat : (2*(h+2))*(middleBand n k P (2^h)).card ≤ (h+1)*k+k := by exact_mod_cast bound
  rw [mul_comm 2,mul_assoc,←Nat.succ_mul] at nat
  exact Nat.le_of_mul_le_mul_left nat (by omega)

end Window.BlockPrice.Sieve
