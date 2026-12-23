import Held
namespace Window.Missing
open Window.K Window.Samples Window.Warning Finset

variable {k p s d L r v N M n y : ℕ}

theorem split_witness (k n L : ℕ) (left : 2^d ∣ ways n k)
    (right : 2^d ∣ ways (n+2^L) k) (N : ℕ) :
    (support k L d N).card<(support k (L+1) d N).card := by
  apply strict_change (Nat.le_succ _) left right (Nat.add_mod_right _ _).symm
  intro h
  have u := (Nat.modEq_iff_dvd' (Nat.le_add_right n (2^L))).mp h
  rw [Nat.add_sub_cancel_left] at u
  have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp u
  omega

theorem highest (hi : k<2*2^p) (check : valid k p s (r,v)=true)
    (paid : v≤d) (N : ℕ) :
    (support k (p+s+(d-v)) d N).card<(support k (p+s+(d-v)+1) d N).card := by
  obtain ⟨_,st,init⟩ := valid_iff.mp check
  let j := d-v
  let t := reverseDigits k p s r v 0 j
  have e : v+j=d := Nat.add_sub_of_le paid
  have x : reading k p s r t ≡ 0 [MOD 2^(v+j)] :=
    st.reach hi 0 j (Nat.modEq_zero_iff_dvd.mpr init)
  have other := (st.precision hi (t+2^j) t j).mpr (Nat.add_mod_right _ _)
  have left := Nat.modEq_zero_iff_dvd.mp x
  have right := Nat.modEq_zero_iff_dvd.mp (other.trans x)
  rw [e,reading] at left right
  rw [Nat.mul_add,←Nat.add_assoc,stride,←pow_add] at right
  exact split_witness k _ _ left right N

theorem after14 (lo : 12≤d) (N : ℕ) :
    12<(support 14 (d-1+1) d N).card := by
  have h := highest (by decide : 14<2*2^3)
    (by decide +kernel : valid 14 3 5 (13,9)=true) (by omega : 9≤d) N
  rwa [show 3+5+(d-9)=d-1 by omega,at_maximum14 lo] at h

theorem after46 (lo : 16≤d) (N : ℕ) :
    44<(support 46 (d-3+1) d N).card := by
  have h := highest (by decide : 46<2*2^5)
    (by decide +kernel : valid 46 5 8 (37,16)=true) lo N
  rwa [show 5+8+(d-16)=d-3 by omega,at_maximum46 lo] at h

def end46 (d : ℕ) := max 9 (d-3)

theorem frontier46 (lo : 11≤d) (N : ℕ) :
    (support 46 (end46 d) d N).card=44 ∧
    44<(support 46 (end46 d+1) d N).card := by
  by_cases deep : 16≤d
  · rw [end46,max_eq_right (by omega : 9≤d-3)]
    exact ⟨at_maximum46 deep N,after46 deep N⟩
  obtain ⟨a,b,c,e,f⟩ := pair46
  have good := lowers 37 (by omega : d≤15) a
  suffices h : (support 46 (end46 d) d N).card=44 ∧
      2^d ∣ ways (37+2^end46 d) 46 by
    have g := split_witness _ _ _ good h.2 N
    rw [h.1] at g
    exact ⟨h.1,g⟩
  interval_cases d
  · exact ⟨(drop46 _ _).mpr (by decide),lowers 549 (by decide : 11≤12) b⟩
  · exact ⟨(drop46 _ _).mpr (by decide),b⟩
  · exact ⟨by change (support 46 10 13 N).card=44;rw [width10 le_rfl,small46.1],c⟩
  · exact ⟨by change (support 46 11 14 N).card=44;rw [width11 le_rfl,small46.2.1],e⟩
  · exact ⟨by change (support 46 12 15 N).card=44;rw [width12 le_rfl,small46.2.2],f⟩

end Window.Missing
