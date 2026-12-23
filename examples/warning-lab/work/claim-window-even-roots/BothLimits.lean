import BothColors
import Early
import Digits18E
import Digits18O
import Digits20E
import Digits20O
namespace Window.EvenRoot
open Window.K Window.Warning Window.Samples

theorem screen {m l : ℕ} (side : signBit m=true)
    (a : exactWord m 0 l=true) (b : exactWord m 1 l=true) :
    Cleared m (digits m l) 6 := by
  intro j hj
  right
  rw [flags,side,paint,ite_eq_left rfl]
  rcases (by omega : j=0 ∨ j=1) with rfl|rfl
  · exact ((exact_test _ _ _).mp a).2
  · exact ((exact_test _ _ _).mp b).2

theorem ready18 : Cleared 9 (digits 9 25) 6 := screen sign18 pass18_0 pass18_1
theorem ready20 : Cleared 10 (digits 10 25) 6 := screen sign20 pass20_0 pass20_1

theorem hit18 (n : ℕ) (cap : n<2^33554432) : Extra n 18 ↔ n=37 := by
  have c := extend (by decide) ready18 (by decide : 9*33554432+2^6≤digits 9 25)
    (B:=2^200) (by push_cast; exact start18) n cap
  rw [show 2*9=18 by rfl,early18] at c
  exact by simpa only [List.not_mem_nil,or_false] using c

theorem hit20 (n : ℕ) (cap : n<2^33554432) : Extra n 20 ↔ n=41 := by
  have c := extend (by decide) ready20 (by decide : 10*33554432+2^6≤digits 10 25)
    (B:=2^216) (by push_cast; exact start20) n cap
  rw [show 2*10=20 by rfl,early20] at c
  exact by simpa only [List.not_mem_nil,or_false] using c

theorem both (n k : ℕ) (which : k=18 ∨ k=20) (cap : n<2^33554432) :
    Extra n k ↔ n=2*k+1 := by
  rcases which with rfl|rfl
  · exact hit18 n cap
  · exact hit20 n cap

theorem cap_by_length {n u : ℕ} (short : n.log2<u) : n<2^u := by
  by_cases z : n=0
  · rw [z]; exact Nat.two_pow_pos u
  · exact (Nat.log2_lt z).mp short

theorem lengths (n k : ℕ) (which : k=18 ∨ k=20) (short : n.log2<33554432) :
    Extra n k ↔ n=2*k+1 := by
  exact both n k which (cap_by_length short)

theorem warning_price (n k : ℕ) (which : k=18 ∨ k=20) (short : n.log2<33554432) :
    width (Window.K.size n k true)=width (Window.K.size n k false)+1 ↔ n=2*k+1 :=
  lengths n k which short

theorem all_powers (n k : ℕ) (which : k=18 ∨ k=20) (short : n.log2<33554432) :
    (∃ b : ℕ, (∑ i∈Finset.range (k+1), n.choose i)=2^b) ↔ n≤k ∨ n=2*k+1 := by
  rw [←formula]
  by_cases sm : n≤k
  · exact iff_of_true ⟨n,saturated n k sm⟩ (.inl sm)
  rw [or_iff_right sm,←lengths _ _ which short,power_iff,and_iff_right (by omega : k<n)]

end Window.EvenRoot
