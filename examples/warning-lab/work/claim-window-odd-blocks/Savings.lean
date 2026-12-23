import Tighter
namespace Window.Block
open Window.K Window.Warning

def saved (m : ℕ) : ℕ :=
  let t := (m+1).trailingZeros
  if m+1=2^t then 2*(t-1) else 2*t

theorem log_odd (m : ℕ) (pos : 0 < m) : (2*m+1).log2 = (2*m).log2 := by
  apply (Nat.log2_eq_iff (by omega : 2*m+1≠0)).mpr
  have h := Nat.log2_self_le (by omega : 2*m≠0)
  have p := Nat.lt_log2_self (n:=2*m)
  rw [Nat.pow_succ] at p ⊢
  omega

theorem cap_cases (m : ℕ) :
    cap m = (2*m+1).log2 + if m+1=2^(m+1).trailingZeros then 2 else 0 := by
  let t := (m+1).trailingZeros
  change max _ (t+2) = _ + if m+1=2^t then 2 else 0
  split
  · rename_i e
    have log : (2*m+1).log2=t :=
      (Nat.log2_eq_iff (by omega : 2*m+1≠0)).mpr (by rw [Nat.pow_succ];omega)
    rw [log]
    omega
  · rename_i ne
    obtain ⟨w,odd,hw⟩ := depth_form (true_depth (Nat.succ_pos m))
    change m+1=2^t*w at hw
    have gt : 3 ≤ w := by
      have val := Nat.odd_iff.mp odd
      have no : w ≠ 1 := fun eq => ne (by rw [eq,Nat.mul_one] at hw;exact hw)
      omega
    have three := Nat.mul_le_mul_left (2^t) gt
    have le : t+2 ≤ (2*m+1).log2 := by
      rw [Nat.le_log2 (by omega : 2*m+1≠0),Nat.pow_add]
      have := Nat.two_pow_pos t
      omega
    omega

theorem extra_places (m : ℕ) (pos : 0 < m) :
    Odd.depth m = cap m + saved m := by
  rw [old_price,cap_cases,log_odd _ pos,saved]
  dsimp only
  split
  · rename_i e
    have ne : (m+1).trailingZeros ≠ 0 := by
      intro eq
      rw [eq,Nat.pow_zero] at e
      omega
    omega
  · omega

theorem exact_saving (m : ℕ) (pos : 0 < m) :
    Odd.bound m = stop m * 2^saved m := by
  rw [Odd.bound,extra_places _ pos,stop,Nat.pow_add,Nat.mul_assoc]

theorem improvement (m : ℕ) (pos : 0 < m) :
    stop m ∣ Odd.bound m :=
  ⟨2^saved m,exact_saving _ pos⟩

theorem trailing_power (s : ℕ) : (2^s:ℕ).trailingZeros = s :=
  trailing_of_depth ⟨dvd_refl _,fun d => Nat.not_succ_le_self s
    ((Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp d)⟩

theorem all_ones (m t : ℕ) (ht : m+1=2^t) :
    cap m = t+2 ∧ saved m = 2*(t-1) ∧
      Extra (2*(2*m+1)+1) (2*m+1) ∧ (2*(2*m+1)+1+1).trailingZeros = cap m := by
  have v : (m+1).trailingZeros=t := by rw [ht,trailing_power]
  have eql : cap m=t+2 := by
    have h := (Nat.log2_eq_iff (by omega : 2*m+1≠0)).mpr
      (show 2^t ≤ 2*m+1 ∧ 2*m+1 < 2^(t+1) by rw [Nat.pow_succ];omega)
    rw [cap_cases,h,v,ite_eq_left ht]
  refine ⟨eql,?_,halfway _,?_⟩
  · simp only [saved,v,ite_eq_left ht]
  · rw [eql,show 2*(2*m+1)+1+1 = 2^(t+2) by rw [Nat.pow_add];omega,trailing_power]

theorem sharp_off_powers (m t : ℕ) (ht : m+1=2^t*3) :
    cap m = (2*m+1).log2 ∧ saved m = 2*t ∧
      Extra (2*(2*m+1)+1) (2*m+1) ∧ (2*(2*m+1)+1+1).trailingZeros = cap m := by
  have given (j x : ℕ) (e : j = 2^x*3) : j.trailingZeros=x := by
    apply trailing_of_depth
    exact ⟨⟨3,e⟩,fun d => (by decide : ¬2 ∣ 3) (Nat.dvd_of_mul_dvd_mul_left
      (Nat.two_pow_pos x) (by rwa [Nat.pow_succ,e] at d))⟩
  have v := given _ _ ht
  have ne : m+1 ≠ 2^t := by have := Nat.two_pow_pos t;omega
  have log : (2*m+1).log2=t+2 := by
    rw [Nat.log2_eq_iff (by omega : 2*m+1≠0),Nat.pow_succ 2 (t+2),Nat.pow_add]
    have := Nat.two_pow_pos t
    omega
  have eql : cap m=(2*m+1).log2 := by rw [cap_cases,v,ite_eq_right ne,Nat.add_zero]
  refine ⟨eql,?_,halfway _,?_⟩
  · simp only [saved,v,ite_eq_right ne]
  · rw [eql,log]
    apply given
    rw [Nat.pow_add]
    omega

end Window.Block
