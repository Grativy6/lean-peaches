import AddressCost

noncomputable section
namespace Stripes.Address
open Density Seeds Frequency Finset Polynomial

variable {a k b d s : ℕ}

/-- The same finite set covers every possible depth and every
    allowance of the chosen parity. -/
theorem parity_cover (pos : 2 ≤ a) (digit : b < 2)
    (room : bill a b + s*capacity a b < vf a + need a) :
    ∃ S : Finset ℕ, S.card ≤ capacity a b ∧
      ∀ k d, k%2=b → Candidate k a d → k%2^(s+1) ∈ S := by
  obtain ⟨h,m,layer,low,cap⟩ := price_witness pos digit
  have fits : h + s*m < vf a+need a :=
    (Nat.add_le_add low (Nat.mul_le_mul_left s cap)).trans_lt room
  obtain ⟨S,size,near⟩ := cover layer fits
  refine ⟨S.image (fun x => b+2*x),card_image_le.trans (size.trans cap),?_⟩
  intro k d rem hit
  have atK := necessary (by omega) hit
  have yes : (2:ℤ)^(vf a+need a) ∣ (onDisk b 1 (poly a)).eval ((k/2:ℕ):ℤ) := by
    have eval : (b:ℤ)+2*((k/2:ℕ):ℤ)=k := by
      exact_mod_cast (show b+2*(k/2)=k by rw [← rem,Nat.mod_add_div])
    rwa [onDisk,eval_comp,eval_add,eval_mul,eval_X,eval_C,eval_C,pow_one,eval]
  rw [pow_succ',Nat.mod_mul,rem]
  exact mem_image_of_mem _ (near _ yes)

theorem both_cover (pos : 2 ≤ a)
    (room : ∀ b < 2, bill a b + s*capacity a b < vf a + need a) :
    ∃ S : Finset ℕ, S.card ≤ capacity a 0+capacity a 1 ∧
      ∀ k d, Candidate k a d → k%2^(s+1) ∈ S := by
  obtain ⟨L,left,even⟩ := parity_cover pos (by decide : 0 < 2) (room 0 (by decide))
  obtain ⟨R,right,odd⟩ := parity_cover pos (by decide : 1 < 2) (room 1 (by decide))
  refine ⟨L∪R,(card_union_le _ _).trans (Nat.add_le_add left right),?_⟩
  intro k d hit
  rcases (show k%2=0 ∨ k%2=1 by omega) with h|h
  · exact mem_union_left _ (even _ _ h hit)
  · exact mem_union_right _ (odd _ _ h hit)

/-- A uniform version when the binary length is the only information
    about the address. -/
theorem block_cover (pos : 2 ≤ a)
    (room : bits a + s*bits a < need a) :
    ∃ S : Finset ℕ, S.card ≤ 2*bits a ∧
      ∀ k d, 4 ≤ d → Seed k a d → k%2^(s+1) ∈ S := by
  have bound (b : ℕ) (_ : b < 2) : bill a b+s*capacity a b < vf a+need a := by
    have top := bill_lt pos b
    have cost := cost_digits (by omega : 0 < a)
    have more := Nat.mul_le_mul_left s (capacity_le pos b)
    unfold floorCost at cost
    omega
  obtain ⟨S,size,keep⟩ := both_cover pos bound
  have := capacity_le pos 0
  have := capacity_le pos 1
  exact ⟨S,by omega,fun k d old hit => keep k d (locate old hit)⟩

theorem even_cover (pos : 2 ≤ a) (even : 2 ∣ a)
    (room : s*(zeroBits a-a.factorization 2) < need a + a.factorization 2) :
    ∃ S : Finset ℕ, S.card ≤ 2*(zeroBits a-a.factorization 2) ∧
      ∀ k d, 4 ≤ d → Seed k a d → k%2^(s+1) ∈ S := by
  have bound (b : ℕ) (_ : b < 2) : bill a b+s*capacity a b < vf a+need a := by
    rw [even_capacity b pos even,bill,even_bill pos even,ite_self,(parts pos).1]
    omega
  obtain ⟨S,size,keep⟩ := both_cover pos bound
  rw [even_capacity 0 pos even,even_capacity 1 pos even,← two_mul] at size
  exact ⟨S,size,fun k d old hit => keep k d (locate old hit)⟩

theorem even_excluded (pos : 2 ≤ a) (even : 2 ∣ a) (last : zeroBits a ≤ a.factorization 2)
    (old : 4 ≤ d) : ¬Seed k a d := by
  have nz := Nat.prime_two.factorization_pos_of_dvd (by omega : a≠0) even
  obtain ⟨S,size,keep⟩ := even_cover (s:=0) pos even (by omega)
  intro seed
  have live := card_pos.mpr (show S.Nonempty from ⟨_,keep _ _ old seed⟩)
  omega

end Stripes.Address
