import Returning
import LastHit

namespace Window.Menu
open Window.K Window.Warning Window.FiniteHits
variable {k a b m L : ℕ}

theorem past_all (hk : 2≤k) : ∃ H, ∀ b≥H, ¬Realizes k b := by
  obtain ⟨N,stop⟩ := (cutoff_iff _).mpr hk
  refine ⟨ways N k,?_⟩
  rintro b big ⟨n,larger,e⟩
  rcases le_total N n with after|before
  · exact stop n after ((power_iff _ _).mpr ⟨larger,b,e⟩)
  · have small := ways_mono_runs k n N before
    rw [e] at small
    exact (Nat.not_lt_of_ge (small.trans big)) Nat.lt_two_pow_self

/-- Prescribe any exponent stride and starting lower bound. One fixed
    subprogression works simultaneously at every precision. -/
theorem beyond (hk : 2≤k) (hm : 0<m) (lo : k≤a) (actual : ways a k=2^b)
    (stride H : ℕ) (pos : 0<stride) :
    ∃ t>0, stride∣t ∧ ∀ j>0, H<b+t*j ∧ ¬Realizes k (b+t*j) ∧ Copies m k (b+t*j) := by
  obtain ⟨u,hu,progress⟩ := progression (by omega) hm lo actual
  obtain ⟨q,endOfHits⟩ := past_all hk
  let t := u*(stride*(H+q+1))
  have price : H+q+1≤t := (Nat.le_mul_of_pos_left _ pos).trans (Nat.le_mul_of_pos_left _ hu)
  refine ⟨t,by omega,dvd_mul_of_dvd_right (dvd_mul_right _ _) u,?_⟩
  intro j hj
  have hi := Nat.le_mul_of_pos_right t hj
  refine ⟨by omega,endOfHits _ (by omega),?_⟩
  unfold t
  rw [Nat.mul_assoc u]
  exact progress _

theorem beyond_half (hk : 2≤k) (hm : 0<m) (H : ℕ) :
    ∃ t>0, ∀ j>0, H<2*k+t*j ∧ ¬Realizes k (2*k+t*j) ∧ Copies m k (2*k+t*j) := by
  obtain ⟨t,z,_,ok⟩ := beyond hk hm (a:=2*k+1) (by omega) (odd_half k).1 1 H (by decide)
  exact ⟨t,z,ok⟩

def Trust (m k : ℕ) :=
  ∀ b≥2*k, (∀ d : ℕ, ∃ n>k, ways n k ≡ 2^b [MOD m^d]) → Realizes k b

def TrustHistory (m k : ℕ) :=
  ∀ b≥2*k, (∃ rows, History m k (2^b) rows) → Realizes k b

theorem weaker (h : Trust m k) : TrustHistory m k := by
  rintro b a ⟨f,s⟩
  exact h b a (fun d => ⟨_,s.big d,s.matchesCount d⟩)

theorem true_small (hm : 1<m) (hk : k≤1) : Trust m k := by
  intro b big read
  interval_cases k
  · have hi := Nat.lt_pow_succ_log_self hm (2^b)
    obtain ⟨n,_,e⟩ := read ((Nat.log m (2^b)).succ)
    rw [zero_limit] at e
    have up := (Nat.one_le_pow b 2 (by decide)).trans_lt hi
    exact ⟨1,by decide,by rw [zero_limit];exact e.eq_of_lt_of_lt up hi⟩
  · have low : 2^2≤2^b := Nat.pow_le_pow_right (by decide) (by omega)
    exact ⟨2^b-1,by omega,by rw [one_count];omega⟩

theorem history_iff (hm : 1<m) : TrustHistory m k ↔ k≤1 := by
  refine ⟨?_,fun h => weaker (true_small hm h)⟩
  intro test
  by_contra! high
  obtain ⟨t,_,all⟩ := beyond_half high (by omega : 0<m) 0
  obtain ⟨_,miss,h⟩ := all 1 (by decide)
  obtain ⟨f,r,_⟩ := h (fun _ => 0)
  exact miss (test _ (Nat.le_add_right _ _) ⟨_,r⟩)

theorem trust_iff (hm : 1<m) : Trust m k ↔ k≤1 :=
  ⟨fun h => (history_iff hm).mp (weaker h),true_small hm⟩

end Window.Menu
