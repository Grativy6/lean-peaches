import StrongerMass
import SparsePanel
noncomputable section
namespace Window.BlockPrice.Sieve
open Window.PowerGap Window.Beyond Window.Beyond.Filtering Finset ArithmeticFunction

variable {n d z : ℕ}

def label (n : ℕ) := ∏ p∈n.primeFactors,p

def amount (z : ℕ) := ∑ i∈Icc 1 z,muQ i^2/i.totient

theorem label_dvd (n : ℕ) : label n∣n := Nat.prod_primeFactors_dvd _

theorem positive (hn : 0<n) : 0<label n := Nat.pos_of_dvd_of_pos (label_dvd n) hn

theorem tower (d z : ℕ) : (d^(z+1)).totient = d^z*d.totient := by
  induction z with
  | zero => simp
  | succ z ih =>
    rw [pow_succ' d (z+1),Nat.totient_mul_of_dvd (dvd_pow_self _ (Nat.succ_ne_zero z)),
        ih,pow_succ' d z,mul_assoc]

theorem weight_total {s : Finset ℕ} (hd : 0<d)
    (support : ∀ i∈s, 0 < i ∧ d∣ i ∧ i∣d^(z+1)) :
    ∑ i∈s,(1:ℚ)/i ≤ 1/(d.totient:ℚ) := by
  have pd := pow_pos hd z
  have p := pow_pos hd (z+1)
  have ph := Nat.totient_pos.mpr p
  have φp : (0:ℚ) < (d^(z+1)).totient := by exact_mod_cast ph
  apply le_of_mul_le_mul_left _ φp
  rw [mul_sum]
  let m := d^(z+1)
  have sub : (∑ i∈s,((d^(z+1)).totient:ℚ)*(1/i)) ≤
      ∑ v∈(d^z).divisors,(v.totient:ℚ) := by
    apply sum_le_sum_of_injOn (fun i => m/i)
    · intro i hi j hj e
      have a := Nat.div_div_self (support i hi).2.2 p.ne'
      change m/(m/i)=i at a
      dsimp only at e
      rw [e] at a
      exact a.symm.trans (Nat.div_div_self (support j hj).2.2 p.ne')
    · intro v hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      obtain ⟨a,b,c⟩ := support i hi
      have div : m/i∣m/d := (Nat.dvd_div_iff_mul_dvd
        (show d∣m from dvd_pow_self _ (Nat.succ_ne_zero z))).mpr
          ((Nat.mul_dvd_mul_right b (m/i)).trans (dvd_of_eq (Nat.mul_div_cancel' c)))
      rw [show m/d=d^z by rw [show m=d^z*d by exact pow_succ d z,Nat.mul_div_cancel _ hd]] at div
      exact Nat.mem_divisors.mpr ⟨div,pd.ne'⟩
    · intro i hi
      obtain ⟨a,_,c⟩ := support i hi
      rw [mul_one_div,div_le_iff₀ (by exact_mod_cast a : (0:ℚ) < i),mul_comm]
      exact_mod_cast get_slice c
    intro _ _ _;positivity
  apply sub.trans
  rw [←Nat.cast_sum,Nat.sum_totient,tower,Nat.cast_mul]
  have : (0:ℚ)<d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  field_simp
  exact le_rfl

theorem price (hd : d∈Icc 1 z) :
    (∑ i∈Icc 1 z with label i=d,(1:ℚ)/i) ≤ muQ d^2/d.totient := by
  by_cases sf : Squarefree d
  · have sq : muQ d^2=1 := by unfold muQ;exact_mod_cast moebius_sq_eq_one_of_squarefree sf
    rw [sq]
    apply weight_total (z:=z) (mem_Icc.mp hd).1
    intro i hi
    obtain ⟨loc,e⟩ := mem_filter.mp hi
    obtain ⟨pi,le⟩ := mem_Icc.mp loc
    rw [←e]
    exact ⟨pi,label_dvd _,(Nat.dvd_prod_primeFactors_pow_self (by omega : i≠0)).trans
      (pow_dvd_pow _ (by omega))⟩
  have empty : (Icc 1 z).filter (fun i => label i=d) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    have e := (mem_filter.mp hi).2
    rw [←e] at sf;exact sf (Nat.squarefree_prod_primeFactors _)
  rw [empty,sum_empty];positivity

theorem total (z : ℕ) : (∑ i∈Icc 1 z,(1:ℚ)/i) ≤ amount z := by
  have maps (i) (hi : i ∈ Icc 1 z) : label i∈Icc 1 z := by
    obtain ⟨p,l⟩ := mem_Icc.mp hi
    exact mem_Icc.mpr ⟨positive p,(Nat.le_of_dvd p (label_dvd _)).trans l⟩
  rw [←sum_fiberwise_of_maps_to maps,amount]
  exact sum_le_sum fun _ hd => price hd

theorem lower (u : ℕ) : (2:ℚ)*u≤3*amount (2^u) := by
  have bound (v : ℕ) : (2:ℚ)/3*v ≤ ∑ i∈Ico (1:ℕ) (2^v), (1:ℚ)/i := by
    induction v with
    | zero => simp
    | succ v ih =>
      rw [pow_succ',←sum_Ico_consecutive _ (Nat.two_pow_pos v)
        (show 2^v≤2*2^v by omega),Nat.cast_succ,mul_add,mul_one]
      exact add_le_add ih (harmonic_block _ (Nat.two_pow_pos _))
  have a := sum_le_sum_of_subset_of_nonneg (f:=fun i:ℕ => (1:ℚ)/i)
    (show Ico 1 (2^u) ⊆ Icc 1 (2^u) from Ico_subset_Icc_self) (fun _ _ _ => by positivity)
  linarith [bound u,total (2^u)]

end Window.BlockPrice.Sieve
