import PartialPeriods

/- Decompose the original losing words at the first loss, without
   computing a list of length 4^t or assuming that a separation is a loss. -/
noncomputable section
namespace Fragments
open Stripes Stripes.Deep Stripes.Share Stripes.Continue Finset
open scoped Classical

variable {x a d n p i t k m y u v q : ℕ}

def lost (x a d t : ℕ) := RunMass.before P (d+2*t) (words x a d t)

theorem sliced (x a d t : ℕ) (wide : d+2*t ≤ 83) :
    Short (lost x a d t) (d+2*t) := by
  intro k l h
  simp only [seen,lost,RunMass.before,mem_filter,mem_range,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 wide),P,
    Nat.mod_lt _ (Nat.two_pow_pos 83),h]

theorem monotone (k a d m y t : ℕ) (h : watch k a d m y t=.lost) :
    watch k a d m y (t+1)=.lost := by
  induction t generalizing m y with
  | zero => contradiction
  | succ t ih =>
    rw [watch] at h ⊢
    dsimp only at h ⊢
    split at h <;> rename_i e
    · rw [ite_eq_left e]
      exact ih _ _ h
    rw [ite_eq_right e]
    split at h <;> rename_i f
    · rw [ite_eq_left f]
      exact ih _ _ h
    rw [ite_eq_right f]
    exact h

theorem early_subset (tr : Transfer x a n p d) (low : x<2^d)
    (cap : baseOrder d p+3*(1+t)<2^d) :
    lost x a d t ⊆ lost x a d (t+1) := by
  intro k h
  obtain ⟨lt,mem⟩ := mem_filter.mp h
  have r := reach_of_lt tr cap
  obtain ⟨C,H⟩ := words_spec tr low r
  have old := (C.sound k mem).1
  let z := k%2^(d+2*(t+1))
  have bound : z<2^(d+2*(t+1)) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have ident : z%2^(d+2*t)=k%2^(d+2*t) := Nat.mod_mod_of_dvd _
    (Nat.pow_dvd_pow 2 (by omega))
  have short : z%2^d=x := by
    rw [←old]
    exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
  have here := H z (by rw [ident];exact mem)
  have index : z/2^d<4^(t+1) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),mul_comm]
    rwa [pow_add,pow_mul,show 2^2=4 by decide] at bound
  have eq : extend x d (z/2^d)=z := by
    rw [extend,Nat.mod_eq_of_lt low,←short,Nat.mod_add_div]
  apply mem_filter.mpr
  refine ⟨lt,mem_image.mpr ⟨z/2^d,mem_filter.mpr ⟨mem_range.mpr index,?_⟩,eq⟩⟩
  rw [eq]
  exact monotone _ _ _ _ _ _ here

theorem depth_size (tr : Transfer x a n p d) (low : x<2^d)
    (wide : d+2*t≤83) (cap : baseOrder d p+3*(1+t)<2^d) :
    Covers x d 83 (lost x a d t) ∧
      (lost x a d t).card=2^(83-(d+2*t))*(count x a d 1 1 t .lost) := by
  have cover := (words_spec tr low (reach_of_lt tr cap)).1
  simpa only [lost,words_count,P] using cover.expand wide

theorem first_round (tr : Transfer x a n p d) :
    count x a d 1 1 1 .lost=2 := by
  have old := tr.terms.1
  have cap : baseOrder d p+3*(1+1)<2^d := by
    have grows (j : ℕ) (past : 7≤j) : 2*j+6<2^j := by
      induction j,past using Nat.le_induction with
      | base => decide
      | succ i _ ih => rw [pow_succ];omega
    have h := grows d old
    unfold baseOrder
    omega
  have start := Deep.initial tr x rfl
  have reach := reach_of_lt tr cap
  rw [←losses]
  by_cases stop : stops x a d p (2^d-1) 1 1
  · rw [halt_count start reach stop]
    rfl
  obtain ⟨_,_,_,_,_,_,_,bill⟩ := grow_count start reach stop
  rw [bill,empty_count,empty_count]
  rfl

theorem advance (tr : Transfer x a n p d) (low : x<2^d)
    (wide : d+2*(t+1)≤83) (cap : baseOrder d p+3*(1+(t+1))<2^d)
    (old : Price (lost x a d t) v)
    (more : count x a d 1 1 (t+1) .lost ≤ 4*count x a d 1 1 t .lost+q) :
    Price (lost x a d (t+1)) (v+q) := by
  have head := depth_size tr low (by omega : d+2*t≤83) (by omega)
  have last := depth_size tr low wide cap
  apply step (sliced _ _ _ _ (by omega)) (sliced _ _ _ _ wide) last.1.small
    (by omega) wide (early_subset tr low (by omega)) old
  rw [head.2,last.2,show 83-(d+2*t)=83-(d+2*(t+1))+2 by omega,pow_add]
  apply le_trans (Nat.mul_le_mul_left _ more)
  exact le_of_eq (by ring)

def Fee (t q : ℕ) := 6+(t-2)*q

theorem trails (tr : Transfer x a n p d) (low : x<2^d)
    (wide : d+2*t≤83) (cap : baseOrder d p+3*(1+t)<2^d) (late : 2≤t)
    (rates : ∀ i,2 ≤ i → i ≤ t → 12*count x a d 1 1 i .lost+4*q=(9+q/4)*4^i)
    (kind : q=0 ∨ q=8) :
    Price (lost x a d t) (Fee t q) := by
  induction t,late using Nat.le_induction with
  | base =>
    have data := depth_size tr low (by omega : d+2*1≤83) (by omega)
    have one : Price (lost x a d 1) 2 :=
      by_scale (sliced _ _ _ _ (by omega)) data.1.small (by omega)
        (by rw [data.2,first_round tr])
    rw [show Fee 2 q=2+4 by simp [Fee]]
    exact advance tr low wide cap one (q:=4)
      (by rw [first_round tr];have h := rates 2 le_rfl le_rfl;rcases kind with rfl|rfl <;> norm_num at h ⊢ <;> omega)
  | succ t old ih =>
    have prior := ih (by omega) (by omega) (fun i l h => rates i l (by omega))
    rw [show Fee (t+1) q=Fee t q+q by
      rw [Fee,Fee,show t+1-2=t-2+1 by omega,add_mul,one_mul,add_assoc]]
    apply advance tr low wide cap prior
    have h := rates t old (Nat.le_succ _)
    have k := rates _ (by omega) le_rfl
    rw [pow_succ] at k
    rcases kind with rfl|rfl <;> omega

end Fragments
