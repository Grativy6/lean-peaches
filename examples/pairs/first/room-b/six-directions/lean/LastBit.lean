import CompareSix

noncomputable section
namespace LastBit
open Six Window.Roots Window.Settling Polynomial Finset
open scoped Classical

def codes : Finset (ZMod (2^9)) := {163,68,293,106,390,13}
def visible (d : ℕ) := ∃ z w : D, z∈places 6 ∧ Six.g w=0 ∧ view d z=view d w

theorem family_eval (x : ℤ) : (cleared 6).eval x =
    x^6-9*x^5+55*x^4-75*x^3+304*x^2+444*x+720 := by
  rw [Six.mod_two_exact]
  unfold Six.g
  ring

theorem family_slope (x : ℤ) : (cleared 6).derivative.eval x =
    6*x^5-45*x^4+220*x^3-225*x^2+608*x+444 := by
  norm_num [cleared,falling,derivative_sub,derivative_mul,derivative_add,C_ofNat]
  ring

theorem explicit (x : ℕ) (p : x∈({11939,13892,30501,37994,40838,61453}:Finset ℕ)) :
    (x : ZMod (2^9))∈(places 6).image (view 9) := by
  have v : (2:ℤ)^(9+9) ∣ (cleared 6).eval x := by
    rw [family_eval]
    fin_cases p <;> decide +kernel
  have s : ¬(2:ℤ)^9 ∣ (cleared 6).derivative.eval x := by
    rw [family_slope]
    fin_cases p <;> decide +kernel
  obtain ⟨z,u,e⟩ := nearby v s
  exact mem_image.mpr ⟨z,(places_iff _ _).mpr u,by rw [e,map_natCast]⟩

theorem six_labels : (places 6).image (view 9)=codes := by
  symm
  apply eq_of_subset_of_card_le
  · intro a m
    unfold codes at m
    fin_cases m
    · convert explicit 11939 (by decide) using 1; decide +kernel
    · convert explicit 13892 (by decide) using 1; decide +kernel
    · convert explicit 30501 (by decide) using 1; decide +kernel
    · convert explicit 37994 (by decide) using 1; decide +kernel
    · convert explicit 40838 (by decide) using 1; decide +kernel
    · convert explicit 61453 (by decide) using 1; decide +kernel
  · exact card_image_le.trans (by rw [Six.family_binary_count];decide +kernel)

theorem special (z : D) (h : Six.g z=0) : view 9 z=362 := by
  have v : (2:ℤ)^(9+9)∣(Six.test ℤ).eval (12650:ℤ) := by
    norm_num [Six.test,Six.g]
  have s : ¬(2:ℤ)^9∣(Six.test ℤ).derivative.eval (12650:ℤ) := by
    norm_num [Six.test,Six.g,derivative_mul,derivative_sub,derivative_pow,C_ofNat]
  obtain ⟨t,u,e⟩ := nearby (x:=12650) v s
  have rt : Six.g t=0 := by simpa [Six.test,Six.g,_root_.map_ofNat] using u
  rw [Six.exactly_one.unique h rt,e,map_natCast]
  decide +kernel

theorem shared : visible 8 := by
  have m : (106:ZMod (2^9))∈(places 6).image (view 9) := by rw [six_labels];decide
  obtain ⟨z,h,p⟩ := mem_image.mp m
  obtain ⟨w,q,_⟩ := Six.exactly_one
  have f : view 9 z=view 9 (106:D) := by rw [p];norm_num [_root_.map_ofNat]
  have v : view 9 w=view 9 (362:D) := by rw [special _ q];norm_num [_root_.map_ofNat]
  refine ⟨z,w,h,q,?_⟩
  rw [coarsen (by decide : 8≤9) f,coarsen (by decide : 8≤9) v]
  norm_num [_root_.map_ofNat]
  decide

theorem price (d : ℕ) : visible d ↔ d≤8 := by
  constructor
  · rintro ⟨z,w,m,h,p⟩
    by_contra! high
    have same := coarsen (by omega : 9≤d) p
    rw [special _ h] at same
    have bad : (362:ZMod (2^9))∈codes := by
      rw [←six_labels]
      exact mem_image.mpr ⟨_,m,same⟩
    exact (by decide : (362:ZMod (2^9))∉codes) bad
  · intro h
    obtain ⟨z,w,p,q,e⟩ := shared
    exact ⟨z,w,p,q,coarsen h e⟩

end LastBit
