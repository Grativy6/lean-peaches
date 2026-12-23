import Catalog
namespace Window.Growing

open Window.K Window.Warning Window.Meters
variable {k d n u : ℕ}

def projected (k d : ℕ) : List ℕ → List ℕ :=
  fun xs => (xs.flatMap fun r => [r,r+2^(k.log2+d)]).filter
    (fun i => decide ((along i k).2%2^(d+1)=0))

def endings (k : ℕ) : ℕ → List ℕ
  | 0 => List.range (2^k.log2)
  | d+1 => projected k d (endings k d)

theorem bit_split (n u : ℕ) :
    n%2^(u+1)=n%2^u ∨ n%2^(u+1)=n%2^u+2^u := by
  have l := Nat.mod_lt n (Nat.two_pow_pos (u+1))
  have eq := Nat.mod_mod_of_dvd n (Nat.pow_dvd_pow 2 (Nat.le_succ u))
  rw [pow_succ] at l
  by_cases p : n%2^(u+1)<2^u
  · exact Or.inl ((Nat.mod_eq_of_lt p).symm.trans eq)
  · right
    rw [Nat.mod_eq_sub_mod (by omega : 2^u≤n%2^(u+1)),
      Nat.mod_eq_of_lt (by omega : n%2^(u+1)-2^u<2^u)] at eq
    omega

theorem all_endings (pass : 2^d ∣ ways n k) : n%2^(k.log2+d)∈endings k d := by
  induction d with
  | zero => exact List.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))
  | succ d ih =>
    have low := ih (dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ d)) pass)
    have high := (power_repeat (k:=k) (d:=d+1) (Nat.mod_modEq n _)).trans
      (Nat.modEq_zero_iff_dvd.mpr pass)
    rw [endings,projected,List.mem_filter]
    constructor
    · refine List.mem_flatMap.mpr ⟨_,low,?_⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      exact bit_split _ _
    · rw [decide_eq_true_eq,count_at]
      exact Nat.mod_eq_zero_of_dvd (Nat.modEq_zero_iff_dvd.mp high)

theorem low_list (pass : 2^d ∣ ways n k) :
    Listed (2^(k.log2+d)) (endings k d) n :=
  ⟨_,all_endings pass,(Nat.mod_modEq _ _).symm⟩

theorem pay_low {b m L : ℕ} (e : Echo k (2^d*m) L n b) (lt : d≤b) :
    2^d ∣ ways n k :=
  Nat.modEq_zero_iff_dvd.mp ((e.2.2.2.2.2.1.of_dvd (dvd_mul_right _ _)).trans
    (Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 2 lt)))

end Window.Growing
