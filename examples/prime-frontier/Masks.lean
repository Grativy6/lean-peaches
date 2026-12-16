import Digits

/-! A table of families of subsets of the finite interval [0,m).
A roster uses bit i. A family uses bit (encode roster). -/
namespace PrimeWorkshop.Frontier.Mask

abbrev Bag := Finset ℕ
def encode (s : Bag) := ∑ i ∈ s, 2^i

theorem fresh {i x : ℕ} (h : x.testBit i = false) :
    2^i + x = 2^i ||| x := by
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not] at h
  let y := x / 2^i / 2
  let z := x % 2^i
  have lo : z < 2^i := Nat.mod_lt _ (Nat.two_pow_pos _)
  have e : x = 2^(i+1)*y+z := by
    have eq : x/2^i = 2*y := by unfold y;omega
    rw [pow_succ,mul_assoc,←eq,add_comm]
    exact (Nat.mod_add_div x _).symm
  rw [e,add_left_comm, Nat.two_pow_add_eq_or_of_lt (by rw [pow_succ];omega : 2^i+z < 2^(i+1)),
      Nat.two_pow_add_eq_or_of_lt (by rw [pow_succ];omega : z < 2^(i+1))]
  have f : 2^i+z = 2^i ||| z := by simpa using Nat.two_pow_add_eq_or_of_lt lo 1
  rw [f,←Nat.or_assoc,←Nat.or_assoc,Nat.or_comm (2^i)]

theorem bit (s : Bag) (i : ℕ) : (encode s).testBit i = true ↔ i ∈ s := by
  induction s using Finset.induction_on generalizing i with
  | empty => simp [encode]
  | @insert x s h ih =>
    have off : (encode s).testBit x = false := by
      apply Bool.eq_false_iff.mpr
      exact mt (ih x).mp h
    rw [encode,Finset.sum_insert h]
    change (2^x+encode s).testBit i = true ↔ _
    rw [fresh off,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,ih,Finset.mem_insert,eq_comm (a:=x)]

theorem bound {n : ℕ} {s : Bag} (sub : s ⊆ Finset.range n) : encode s < 2^n := by
  have le := Finset.sum_le_sum_of_subset_of_nonneg sub
    (f:= fun i => (2:ℕ)^i) (by intros;exact Nat.zero_le _)
  have eq : ∑ i ∈ Finset.range n, (2:ℕ)^i = 2^n-1 := by
    clear le sub
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,pow_succ]
      have := Nat.two_pow_pos n
      omega
  rw [eq] at le
  unfold encode
  have := Nat.two_pow_pos n
  omega

theorem address {n x : ℕ} (small : x < 2^n) :
    ∃ s ⊆ Finset.range n, encode s = x := by
  refine ⟨(Finset.range n).filter fun i => x.testBit i, Finset.filter_subset ..,?_⟩
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [bit,Finset.mem_filter,Finset.mem_range]
  exact ⟨And.right,fun h => ⟨by
    by_contra! le
    exact Bool.false_ne_true (((Nat.testBit_lt_two_pow
      (small.trans_le (Nat.pow_le_pow_right (by decide) le))).symm.trans h)),h⟩⟩

def holds (data : ℕ) (s : Bag) := data.testBit (encode s) = true

theorem equal {s t : Bag} : encode s = encode t ↔ s=t := by
  constructor
  · intro e
    ext i
    rw [←bit,e,bit]
  exact congrArg _

theorem start (s : Bag) : holds 1 s ↔ s=∅ := by
  rw [holds,bitOne,show 0=encode ∅ by simp [encode],equal]

end PrimeWorkshop.Frontier.Mask
