import FirstList

/-! An all-blank first batch preserves the same s. One visible group
admits the two-check strategy. Two visible groups need one more bit
at most. If more than s attempts were delivered, no tie is possible. -/
namespace Mailing

theorem one_group {k : Mask} {m : Batch} {d r s : ℕ} {x : Slot} (w : World)
    (hx : k x = true) (sub : ∀ y, k y = true → y.1 = x.1)
    (fit : checks r d s m) (er : missed m k < d) :
    wins (r+1) (child full k w) (d - missed m k) (d+s-size m) := by
  obtain ⟨p,q,yes⟩ := single_group hx w
  have lo := weight_bound (m:=m) sub
  obtain ⟨lim,pay⟩ := fit.2.2 x.1
  have eq := partition m k
  rw [show d+s-size m = d - missed m k + (s-heard m k) by omega]
  apply two_checks yes
  have := Nat.mul_le_mul_left (2*r+1) (Nat.sub_le_sub_left lo s)
  omega

theorem build {m : Batch} {r d s : ℕ}
    (fit : checks r d s m) (tailOK : wins (r+1) full (d-size m) (d-size m+s)) :
    starts r d s m := by
  refine ⟨fit.1,?_⟩
  intro k w er
  have eq := partition m k
  by_cases many : s < heard m k
  · exact early (covered fit.2.1 (by omega) w) _ _ _
  by_cases found : ∃ x, k x = true
  · obtain ⟨x,seen⟩ := found
    by_cases together : ∀ y, k y = true → y.1 = x.1
    · exact one_group w seen together fit er
    push Not at together
    obtain ⟨y,other,ne⟩ := together
    obtain ⟨z,test⟩ := separate_groups other seen ne w
    exact one_check test (by omega) _
  have silentMask : k = fun _ => false := by
    funext x
    cases hx : k x
    · rfl
    exact (found ⟨x,hx⟩).elim
  have all : missed m k = size m := by rw [silentMask]; simp [missed,size]
  rw [all,silentMask,silent,show d+s-size m = d-size m+s by omega]
  exact tailOK

theorem sufficient {r d s : ℕ} (ok : rule r d s) : wins (r+1) full d (d+s) := by
  induction r generalizing d with
  | zero => exact (last d s).mpr ok
  | succ r ih =>
    obtain ⟨a,fit,tailOk⟩ := ok
    exact Or.inr ⟨deal a,build (balanced fit) (by rw [deal_size]; exact ih tailOk)⟩

theorem exact_rule (r d s : ℕ) : wins (r+1) full d (d+s) ↔ rule r d s :=
  ⟨necessary,sufficient⟩

theorem first_iff (m : Batch) (r d s : ℕ) :
    starts r d s m ↔ checks r d s m ∧ rule r (d-size m) s := by
  refine ⟨fun ok => ⟨needed ok,?_⟩,fun a => build a.1 (sufficient a.2)⟩
  by_cases low : size m < d
  · have win := blank_path ok.2
    rw [show d+s-size m = d-size m+s by omega] at win
    exact necessary win
  rw [Nat.sub_eq_zero_of_le (by omega)]
  exact empty_rule ..

#print axioms exact_rule
#print axioms first_iff
end Mailing
