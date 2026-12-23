import SharedFactor
import SharpWindow
noncomputable section
namespace Window.Shorter
open Polynomial Window.Slots Window.Settling Window.FiniteHits Finset

def rate (k : ℕ) := samples k+k+4
def rows (k : ℕ) := rate k*(2*k-2)+1
def cutoff (k : ℕ) := rate k*(2*k-1)

def board (k : ℕ) (u : Inputs k (rows k)) (i : Fin (2*k-2)) :=
  signed (rows k+samples k+k+2) ((joined k u).coeff (i.val+1))

variable {k : ℕ}

theorem squeeze (hk : 2≤k) :
    ∃ u v : Inputs k (rows k), u≠v ∧ board k u=board k v := by
  apply Fintype.exists_ne_map_eq_of_card_lt
  simp only [Inputs,Row,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    ←pow_mul,←pow_add]
  apply Nat.pow_lt_pow_right (by decide : 1<2)
  rw [show rows k+samples k+k+2+2=rows k+rate k by unfold rate;omega,
    ←Nat.mul_add,show k-2+1+(k-1+1)=(2*k-2)+1 by omega, Nat.mul_succ, Nat.add_mul]
  exact Nat.add_lt_add_left (Nat.lt_succ_self _) _

theorem same_high (hk : 2≤k) {u v : Inputs k (rows k)} (h : board k u=board k v) :
    joined k u-joined k v = C ((joined k u-joined k v).coeff 0) := by
  ext i
  cases i with
  | zero => rw [coeff_C_zero]
  | succ i =>
    rw [coeff_C,ite_eq_right (by omega),coeff_sub,sub_eq_zero]
    by_cases low : i<2*k-2
    · exact signed_inj (joined_size u _ (by omega)) (joined_size v _ (by omega))
        (congrFun h ⟨i,low⟩)
    · have p := joined_degree hk u
      have q := joined_degree hk v
      rw [coeff_eq_zero_of_natDegree_lt (by omega : (joined k u).natDegree < i+1),
        coeff_eq_zero_of_natDegree_lt (by omega : (joined k v).natDegree < i+1)]

theorem blank_price (hk : 2≤k) : rows k+samples k+k+2+1=cutoff k := by
  have eq : cutoff k=rate k*(2*k-2)+rate k := by
    rw [cutoff,←Nat.mul_succ,Nat.succ_eq_add_one,show 2*k-2+1=2*k-1 by omega]
  rw [eq,rows]
  unfold rate
  omega

-- Encoding only the nonconstant coefficients saves one degree of freedom.
theorem certificate (hk : 2≤k) :
    ∃ (c : ℤ) (A B : ℤ[X]), c≠0 ∧ c.natAbs≤2^cutoff k ∧
      A*cleared k+B*(cleared k).derivative=C c := by
  obtain ⟨u,v,ne,h⟩ := squeeze hk
  have eq := same_high hk h
  let c := (joined k u-joined k v).coeff 0
  refine ⟨c,build u.1-build v.1,build u.2-build v.2,?_,?_,?_⟩
  · intro z
    change joined k u-joined k v=C c at eq
    rw [z,map_zero] at eq
    exact ne (joined_inj (by omega : 0<k) (sub_eq_zero.mp eq))
  · unfold c
    rw [coeff_sub,←blank_price hk,pow_succ,mul_two]
    exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add
      (joined_size u 0 (Nat.zero_le _)) (joined_size v 0 (Nat.zero_le _)))
  · rw [show C c=joined k u-joined k v from eq.symm,joined,joined]
    ring

theorem ordinary_roots (hk : 2≤k) :
    ∃ s : Finset FieldOfRoots, s.card=k ∧ Zeros (cleared k) s := by
  obtain ⟨_,_,_,ne,_,c⟩ := certificate hk
  obtain ⟨s,size,z⟩ := distinct_roots ne c
  exact ⟨s,size.trans (cleared_degree k).2,z⟩

theorem price_safe (hk : 2≤k) : Window.Derivative.Safe k (cutoff k) := by
  intro n high slope
  obtain ⟨c,A,B,ne,le,cert⟩ := certificate hk
  have e := congrArg (eval (n:ℤ)) cert
  rw [eval_add,eval_mul,eval_mul,eval_C] at e
  have left : (2:ℤ)^(cutoff k+1) ∣ (cleared k).eval (n:ℤ) :=
    dvd_trans (pow_dvd_pow _ (Nat.le_add_left _ _)) high
  have h := dvd_add (dvd_mul_of_dvd_right left (A.eval (n:ℤ)))
    (dvd_mul_of_dvd_right slope (B.eval (n:ℤ)))
  rw [e] at h
  exact (Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self (cutoff k))).not_ge
    ((absolute_floor ne h).trans le)

end Window.Shorter
