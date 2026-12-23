import Block17
namespace Window.Block
open Window.K Window.Warning

theorem high_check (t : ℕ) (h : segment 0 t / radix t < segment 0 t % radix t) :
    ¬ Live t := by
  intro g
  rw [←balanced] at h
  exact h.not_ge (live_small g)

theorem upper17 : ¬Live 17 := high_check 17 check17

theorem first_open {k n : ℕ} (lo : 5≤k) (odd : Odd k)
    (hit : Extra n k) (later : n≠2*k+1) (miss : ¬n+1∣Nat.lcmUpto k) :
    ∃ t≥18, k=limit t ∧ Live t ∧ n=position t (proposed t) := by
  obtain ⟨t,l,e,h,z⟩ := bigger_limit lo odd hit later miss
  refine ⟨t,?_,e,h,z⟩
  by_contra! low
  rcases (show t≤16 ∨ t=17 by omega) with u|rfl
  · exact table16 l u h
  · exact upper17 h

theorem no_exception_below {k n : ℕ} (lo : 5≤k) (hi : k<524287) (odd : Odd k)
    (hit : Extra n k) (later : n≠2*k+1) : n+1∣Nat.lcmUpto k := by
  by_contra miss
  obtain ⟨t,l,e,_,_⟩ := first_open lo odd hit later miss
  have large := Nat.pow_le_pow_right (by decide : 0<2) (show 19≤t+1 by omega)
  change 524288≤widthAt t at large
  have := limit_succ t
  omega

def Rival (k n : ℕ) := ∃ t≥18, k=limit t ∧ Live t ∧ n=position t (proposed t)

theorem later_iff (n k : ℕ) (lo : 5≤k) (odd : Odd k) :
    Extra n k ↔ n=2*k+1 ∨
      (2*k+1<n ∧ (n+1∣Nat.lcmUpto k ∨ Rival k n) ∧
       (along n k).2 = 2^((along n k).2).log2) := by
  rw [along_exact]
  constructor
  · intro hit
    rcases Nat.eq_or_lt_of_le (lower_half _ _ hit) with e|e
    · exact Or.inl e.symm
    refine Or.inr ⟨e,or_iff_not_imp_left.mpr (first_open lo odd hit e.ne'),?_⟩
    obtain ⟨_,b,h⟩ := (power_iff _ _).mp hit
    simp only [h,Nat.log2_two_pow]
  · rintro (rfl|⟨gt,_,eq⟩)
    · exact halfway k
    · exact (power_iff _ _).mpr ⟨by omega,_,eq⟩

end Window.Block
