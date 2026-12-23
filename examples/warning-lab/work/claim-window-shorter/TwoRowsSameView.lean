import LeadingDigits

namespace Window.Meters
open Window.K Window.Warning

-- At k=1 the perfect reference count is itself realized by a row.
-- Include all low row digits in the same limited observation.
theorem distinct_answers (ms : Finset ℕ) (ok : ∀ m∈ms, 0<m) (L d N : ℕ) :
    ∃ x≥N, ∃ y>x, ∃ b≥L,
      Extra x 1 ∧ ¬Extra y 1 ∧ ways x 1=2^b ∧
      (ways y 1).log2=b ∧ ways y 1/2^(b-L)=2^L ∧
      x ≡ y [MOD 2^d] ∧ ways x 1 ≡ ways y 1 [MOD 2^d] ∧
      ∀ m∈ms, x ≡ y [MOD m] ∧ ways x 1 ≡ ways y 1 [MOD m] := by
  obtain ⟨y,_,b,big,⟨_,le,g,lg,hi,lo,bad⟩,other⟩ :=
    family (by decide : 0<1) ms ok L d (N+2)
  let x := 2^b-1
  have many := Nat.lt_two_pow_self (n:=b)
  have e : ways x 1=2^b := by rw [one_count];unfold x;omega
  have r : x<y := by rw [one_count] at g;unfold x;omega
  have good := (power_iff x 1).mpr ⟨by unfold x;omega,b,e⟩
  have shift {m : ℕ} (h : ways y 1 ≡ 2^b [MOD m]) :
      x ≡ y [MOD m] ∧ ways x 1 ≡ ways y 1 [MOD m] := by
    have v : ways x 1 ≡ ways y 1 [MOD m] := by rw [e];exact h.symm
    refine ⟨?_,v⟩
    rw [one_count,one_count] at v
    exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) v
  exact ⟨x,by unfold x;omega,y,r,b,le,good,bad,e,lg,hi,(shift lo).1,
    (shift lo).2,fun _ h => shift (other _ h)⟩

def row24 : ℕ := 456109440139776983982819608372378274937271173518458896

set_option exponentiation.threshold 5000
set_option maxRecDepth 12000

theorem example24 :
    (ways row24 24).log2=4199 ∧
    ways row24 24 / 2^(4199-83)=2^83 ∧
    ways row24 24 / 2^(4199-84)=2^84+1 ∧
    ways row24 24%2^42=0 ∧ ways row24 24%2^43=2^42 ∧
    ways row24 24%(2^17-1)=1 ∧ ways row24 24%(2^19-1)=1 ∧
    ways row24 24%(2^13-1)=1 ∧
    ways row24 24 > 2^4199 := by
  rw [show ways row24 24=(along row24 24).2 by rw [along_exact]]
  decide +kernel

theorem full_match :
    Echo 24 (2^42*(2^17-1)*(2^19-1)*(2^13-1)) 83 row24 4199 := by
  obtain ⟨a,b,_,_,_,_,_,_,h⟩ := example24
  refine ⟨by decide,by decide,h,a,b,?_,?_⟩
  · rw [show ways row24 24=(along row24 24).2 by rw [along_exact]]
    unfold Nat.ModEq
    decide +kernel
  · intro yes
    obtain ⟨_,e,eq⟩ := (power_iff _ _).mp yes
    rw [eq,Nat.log2_two_pow] at a
    exact h.ne (by rw [eq,a])

end Window.Meters
