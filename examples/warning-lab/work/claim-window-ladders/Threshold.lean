import DoubleLog

namespace Window.Difference
open Window.K Window.Warning Finset

/-- An upper bound linear in the binary length of the binary length.
    The constants may depend on the swap allowance alone. -/
def Sparse (k : ℕ) :=
  ∃ A B : ℕ, ∀ N : ℕ, ∀ s : Finset ℕ, (∀ n ∈ s, n ≤ N ∧ Extra n k) →
    s.card ≤ A+B*N.log2.log2

theorem eventually_large (j : ℕ) (lo : 4 ≤ j) : j^2 ≤ 2^j := by
  induction j, lo using Nat.le_induction with
  | base => decide
  | succ j h ih =>
    rw [pow_succ (2:ℕ)]
    nlinarith

theorem old_family (k j : ℕ) (small : k ≤ 1) :
    ∃ s : Finset ℕ, s.card = 2^j-1 ∧ ∀ n ∈ s, n ≤ 2^(2^j) ∧ Extra n k := by
  let f (i : ℕ) := 2^(i+2)-1
  have high (i : ℕ) : 4 ≤ (2:ℕ)^(i+2) :=
    Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2 ≤ i+2)
  have plus (i : ℕ) : f i+1=2^(i+2) := by unfold f;have := high i;omega
  have inj : Function.Injective f := by
    intro a b e
    have eq : 2^(a+2)=(2:ℕ)^(b+2) := by rw [←plus,←plus,e]
    exact Nat.add_right_cancel (Nat.pow_right_injective (by decide : 1<2) eq)
  refine ⟨(range (2^j-1)).image f,by rw [card_image_of_injective _ inj,card_range],?_⟩
  intro n h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  have lt := mem_range.mp hi
  have bound := Nat.pow_le_pow_right (by decide : 0<2) (by omega : i+2≤2^j)
  refine ⟨(Nat.le_add_right _ 1).trans ((plus i).trans_le bound),?_⟩
  rcases (by omega : k=0 ∨ k=1) with rfl|rfl
  · have := high i
    rw [zero_iff]
    unfold f
    omega
  · exact (one_iff _).mpr ⟨i+2,by omega,plus i⟩

theorem sparse_iff (k : ℕ) : Sparse k ↔ 2 ≤ k := by
  constructor
  · rintro ⟨A,B,h⟩
    by_contra! small
    let j := 2*(A+B+2)
    obtain ⟨s,e,hit⟩ := old_family k j (by omega)
    have bound := h _ _ hit
    rw [e,Nat.log2_two_pow,Nat.log2_two_pow] at bound
    have lt : A+B*j+1 < j^2 := by unfold j;nlinarith
    have p := eventually_large j (by unfold j;omega)
    omega
  · intro hk
    refine ⟨k*height k 0+k*(k-1),k*(k-1),?_⟩
    intro N s hit
    have h := universal k N hk s hit
    rw [Nat.mul_succ,←Nat.add_assoc,add_right_comm] at h
    exact h

end Window.Difference
