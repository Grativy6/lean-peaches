import Filter19
namespace Window.PrimeBand
open Window.Turn Window.Warning Window.Growing

theorem first_mod_of_same {d x y : ℕ} (deep : 0<d)
    (t : Same (17^d) x y) (apart : ¬x ≡ y [MOD 17^d]) :
    x%17=1 ∧ y%17=9 ∨ y%17=1 ∧ x%17=9 := by
  have a := t.lower (dvd_pow_self 17 deep.ne')
  rcases lt_trichotomy (x%17) (y%17) with e|e|e
  · exact Or.inl (by simpa only [checks17.2,List.mem_singleton,Prod.mk.injEq] using listed (by decide) e a)
  · exact (apart (within checks17.1 (by decide) e t)).elim
  · exact Or.inr (by simpa only [checks17.2,List.mem_singleton,Prod.mk.injEq] using listed (by decide) e a.symm)

theorem period136 : 2^136 ≡ 1 [MOD 289] := by decide +kernel

theorem one_mod136 {b : ℕ} (e : 2^b ≡ 2 [MOD 289]) : b%136=1 := by
  have list : ∀ j : Fin 136, 2^j.val%289=2 → j.val=1 := by decide +kernel
  apply list ⟨b%136,by omega⟩
  exact (same_cycle period136 (Nat.mod_modEq b 136)).trans e

theorem stationary {x b : ℕ} (h : x%17=1) (see : Seen 289 b x) : b%136=1 := by
  have w := cross17.2.1.constant (dvd_refl 17) (at_one h)
  have v : atRow count16 1 ≡ left b [ZMOD (289:ℤ)] := w.trans see.1
  rw [count_eq,left,show Window.K.ways 1 16=2 by rfl] at v
  have c : ((2^16*(16:ℕ).factorial)*2:ℕ) ≡
      (2^16*(16:ℕ).factorial)*2^b [MOD 289] := by
    apply Int.natCast_modEq_iff.mp
    push_cast
    exact v
  exact one_mod136 (Nat.ModEq.cancel_left_of_coprime (by decide +kernel) c.symm)

theorem tie_price {b d x y : ℕ} (deep : 2≤d)
    (a : Seen (17^d) b x) (c : Seen (17^d) b y)
    (apart : ¬ x ≡ y [MOD 17^d]) : b%136=1 := by
  have dv : 289∣17^d := Nat.pow_dvd_pow 17 deep
  rcases first_mod_of_same (by omega) (a.same c) apart with t|t
  · exact stationary t.1 (a.lower dv)
  · exact stationary t.1 (c.lower dv)

-- A genuine power at the center. Treating the late filter as universal
-- would discard this row at the very first digit.
theorem early_control : Extra 33 16 ∧ Window.K.ways 33 16=2^32 ∧ aloud 17 32 1=[] := by
  refine ⟨halfway 16,?_,?_⟩
  · rw [show Window.K.ways 33 16=(along 33 16).2 by rw [along_exact]]
    decide +kernel
  · decide +kernel

theorem seventeen_word :
    aloud 17 17 1=[1,9] ∧ aloud 17 17 2=[] ∧ aloud 19 17 1=[] := by decide +kernel

theorem samples :
    aloud 17 441 1=[1,9] ∧ aloud 17 441 2=[] ∧
    aloud 19 306 2=[209] ∧ aloud 19 306 3=[] := by decide +kernel

end Window.PrimeBand
