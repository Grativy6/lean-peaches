import RobustCount
namespace OneCount
open BinarySlices Finset

def marker (e : ℕ) := 2*2^e+8

theorem marker_fits {e : ℕ} (h : 3 ≤ e) : marker e ≤ top e := by
  have lo := Nat.pow_le_pow_right (by decide : 0 < 2) h
  unfold marker top
  norm_num at lo
  omega

-- The three actual selections on the high side are pleasantly small.
theorem marker_works {e : ℕ} (h : 3 ≤ e) : triple e (marker e) 2 4 3 := by
  have n1' : 0<e := by omega
  have n1 : (1:ℕ) ≠ e+1 := by omega
  have n2 : (2:ℕ) ≠ e+1 := by omega
  have n3 : (3:ℕ) ≠ e+1 := by omega
  have eq : (marker e : ℝ) = 2^(e+1)+8 := by simp [marker,pow_succ,mul_comm]
  have drop0 : (0:ℕ) ∉ ({1,2,e+1} : Finset ℕ) := by simp
  have drop1 : (1:ℕ) ∉ ({2,e+1} : Finset ℕ) := by simp;omega
  refine ⟨⟨{3,e+1},?_,?_,?_⟩,⟨{0,1,2,e+1},?_,?_,?_⟩,⟨{1,2,e+1},?_,?_,?_⟩⟩
  · simp only [insert_subset_iff,singleton_subset_iff,mem_range];omega
  · change mass edge _ = _
    rw [eq,mass,sum_pair n3,beyond (by omega : 2≤e+1)]
    norm_num [edge];ring
  · simp [n3]
  · simp only [insert_subset_iff,singleton_subset_iff,mem_range];omega
  · change mass (twice e) _ = _
    rw [eq,mass,sum_insert drop0,sum_insert drop1,sum_pair n2,twice_top]
    have u (i : ℕ) (lt : i<e) : twice e i = 2^i := by
      simp [twice,bumped,lt.ne,show i≠e+1 by omega]
    rw [u 0 n1',u 1 (by omega),u 2 (by omega)]
    ring
  · rw [card_insert_of_notMem drop0,card_insert_of_notMem drop1,card_pair n2]
  · simp only [insert_subset_iff,singleton_subset_iff,mem_range];omega
  · change mass (bumped (e+1) 2) _ = _
    rw [eq,mass,sum_insert drop1,sum_pair n2]
    simp only [bumped,ite_eq_right n1,ite_eq_right n2,ite_true,Nat.cast_ofNat]
    ring
  · rw [card_insert_of_notMem drop1,card_pair n2]

def splitCount (q a b c : ℕ) :=
  a%q ≠ b%q ∧ a%q ≠ c%q ∧ b%q ≠ c%q

def commonMod (e q : ℕ) :=
  ∃ t,t ≤ top e ∧ ∃ a b c,triple e t a b c ∧ splitCount q a b c

theorem minimal {e q : ℕ} (h : 3 ≤ e) (p : 0 < q) : commonMod e q ↔ 3 ≤ q := by
  constructor
  · rintro ⟨_,_,a,b,c,_,s⟩
    have a' := Nat.mod_lt a p
    have b' := Nat.mod_lt b p
    have c' := Nat.mod_lt c p
    unfold splitCount at s
    omega
  · intro b
    refine ⟨_,marker_fits h,_,_,_,marker_works h,?_⟩
    by_cases big : 4 < q
    · rw [splitCount,Nat.mod_eq_of_lt (by omega : 2<q),
        Nat.mod_eq_of_lt (by omega : 4<q),Nat.mod_eq_of_lt (by omega : 3<q)]
      decide
    interval_cases q <;> unfold splitCount <;> decide

theorem pivot_binary (e : ℕ) :
    ((e+1)%2 ≠ 1%2) ↔ e%2=1 := by omega

end OneCount
