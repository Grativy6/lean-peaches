import Jets

noncomputable section
namespace Stripes.Tree
open Polynomial

def Captures (m : ℕ) (l : List ℤ) (P : ℤ[X]) :=
  ∀ i ≤ m, l[i]? = some (P.coeff i)

theorem Captures.linear_step {m : ℕ} {l : List ℤ} {P : ℤ[X]} (h : Captures m l P)
    (x y : ℤ) : Captures m (linear x y l) ((C x+C y*X)*P) := by
  intro i hi
  rw [linear,List.getElem?_zipWith,h i hi,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_C_mul]
  cases i with
  | zero => simp
  | succ i => rw [List.getElem?_cons_succ,h i (by omega),coeff_X_mul]

theorem Captures.plus_step {m : ℕ} {l b : List ℤ} {P B : ℤ[X]}
    (h : Captures m l P) (g : Captures m b B) (z : ℤ) :
    Captures m (plusScaled l z b) (P+C z*B) := by
  intro i hi
  rw [plusScaled,List.getElem?_zipWith,h i hi,g i hi,coeff_add,coeff_C_mul]

theorem jet_correct (k a d m c : ℕ) :
    Captures m (jet k a d m c).1 (onDisk a d (segment k c)) ∧
    Captures m (jet k a d m c).2.1 (onDisk a d (base c)) ∧
    (jet k a d m c).2.2 = k.choose c := by
  induction c with
  | zero =>
    have one : Captures m (1 :: List.replicate m 0) 1 := by
      intro i hi
      cases i with
      | zero => simp
      | succ i => rw [List.getElem?_cons_succ, List.getElem?_replicate,coeff_one];simp [show i < m by omega]
    have x := one.linear_step a (2^d)
    rw [mul_one] at x
    simp only [jet,segment,base,onDisk,one_comp,X_comp,Nat.choose_zero_right]
    exact ⟨one,x,trivial⟩
  | succ c ih =>
    obtain ⟨p,b,bin⟩ := ih
    have dv : (k.choose c)*(k-c)/(c+1) = k.choose (c+1) := by
      rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos _)]
    rw [jet,segment_next,base_next,disk_add,disk_mul,disk_mul,disk_mul,pole_term,
        show onDisk a d (C (w k (c+1))) = C (w k (c+1)) by simp [onDisk]]
    simp only [bin,dv,Nat.cast_succ,w]
    exact ⟨(p.linear_step _ _).plus_step b _,b.linear_step _ _,trivial⟩

def digit (code : ℕ) : ℤ[X] := if code=0 then 1 else if code=1 then X else 1+X

theorem digit_coeff (code i v : ℕ) : (digit code).coeff i * 2^v =
    (if i=0 ∧ code≠1 ∨ i=1 ∧ code≠0 then (2:ℤ)^v else 0) := by
  by_cases z : code=0
  · simp [digit,z,coeff_one,ite_mul]
  by_cases l : code=1
  · simp [digit,l,coeff_X,ite_mul,eq_comm]
  by_cases h : i=0
  · simp [digit,h,z,l]
  simp [digit,z,l,h,coeff_one,coeff_X,ite_mul,eq_comm]

theorem verified_jet {k a d c v code : ℕ} (pass : checkJet k a d c v code)
    (pos : 0 < d) (min : d ≤ v) :
    Exhibits (onDisk a d (segment k c)) v (digit code) := by
  simp only [checkJet,matchesCode,List.all_eq_true,List.mem_range,beq_iff_eq] at pass
  apply from_coeff
  intro i
  rw [digit_coeff]
  by_cases lt : i < v/d+1
  · have h := pass i lt
    rw [(jet_correct k a d (v/d) c).1 _ (by omega)] at h
    exact h
  have bound := (Nat.div_lt_iff_lt_mul pos).mp (by omega : v/d < i)
  have high : (2:ℤ)^(v+1) ∣ (onDisk a d (segment k c)).coeff i := by
    rw [onDisk_coeff,← pow_mul,mul_comm d]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ bound) _
  have big := Nat.div_pos min pos
  rw [Int.emod_eq_zero_of_dvd high,ite_eq_right (by omega)]

theorem jet_layer {k a d c v code : ℕ} (pass : checkJet k a d c v code)
    (pos : 0 < d) (min : d ≤ v) :
    Layer (onDisk a d (segment k c)) v (if code=0 then 0 else 1) := by
  have h := verified_jet pass pos min
  by_cases z : code=0
  · simp only [digit,ite_eq_left z] at h ⊢
    exact unit_layer h
  rw [digit,ite_eq_right z] at h
  rw [ite_eq_right z]
  split at h
  · simpa using from_digit h (by simp)
  · have deg : ((1+X:ℤ[X]).map red).natDegree=1 := by simp
    exact deg ▸ from_digit h (fun bad => by rw [bad,natDegree_zero] at deg;contradiction)

end Stripes.Tree
