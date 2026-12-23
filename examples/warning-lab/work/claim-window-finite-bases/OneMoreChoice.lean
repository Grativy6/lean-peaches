import Recovery
namespace Window.Menu
open Window.K Window.Warning Window.Growing Window.Fold
namespace Place

variable (c : Place)
theorem flat_stable : Stable c.flat := by
  intro q x y h
  exact ((h.mul_left _).add ((h.pow 2).mul_left _)).add
    ((stable_value c.tail h).mul_left _)

-- One less visible row digit after the stationary test.
theorem trim (quiet : c.p∣c.B) {t s d : ℕ} (e : s ≡ t [MOD c.p^d]) :
    c.whole s ≡ c.whole t [ZMOD (c.p:ℤ)^(d+2)] := by
  have h := Int.natCast_modEq_iff.mpr e
  rw [Nat.cast_pow] at h
  rw [c.second_form quiet s,c.second_form quiet t,pow_add,mul_comm ((c.p:ℤ)^d)]
  exact (c.flat_stable h).mul_left'.add_left _

theorem limited (quiet : c.p∣c.B) (y d : ℕ) :
    c.atDepth y (d+2) ↔ ∃ i : Fin (c.p^d),
      (along (c.a+c.p*i.val) c.k).2 ≡ y [MOD c.p^(d+2)] := by
  rw [c.at_index]
  simp only [along_exact]
  constructor
  · rintro ⟨t,h⟩
    have pos := c.pos
    exact ⟨⟨t%(c.p^d),Nat.mod_lt _ (by positivity)⟩,
      (c.scaled _ _ _).mp ((c.trim quiet (Nat.mod_modEq t _)).trans h)⟩
  · rintro ⟨i,h⟩
    exact ⟨i.val,(c.scaled _ _ _).mpr h⟩

theorem two (quiet : c.p∣c.B) (y : ℕ) :
    c.atDepth y 2 ↔ ways c.a c.k ≡ y [MOD c.p^2] := by
  rw [c.unroll (c.second_form quiet) c.flat_stable y 0,c.coarse,and_iff_left]
  exact ⟨0,by simp [Int.ModEq]⟩

end Place

theorem depth2_18 (b : ℕ) :
    Attainable 18 (19^2) b ↔ (b%18=10 → b%342=10) := by
  by_cases e : b%18=10
  · have p := small.only (b:=b) e small_table.2.1 (by decide : 0<2)
    rw [iff_true_intro e,true_implies]
    exact p.trans (((small.site 10).two small_table.2.2.1 (2^b)).trans (small_gate b))
  · exact (all18 b 0).trans (by simp [e])

theorem third18 {b : ℕ} (h : b%18=10) :
    Attainable 18 (19^3) b ↔
      ∃ i : Fin 19, (along (29+19*i.val) 18).2 ≡ 2^b [MOD 19^3] := by
  have p := small.only (b:=b) h small_table.2.1 (by decide : 0<3)
  apply p.trans
  have eq := (small.site 10).limited small_table.2.2.1 (2^b) 1
  rw [pow_one] at eq
  exact eq

theorem reuse22 (j d : ℕ) : Attainable 22 (29^d) (6+812*j) := by
  have h := (recovery22 (b:=6+812*j) (by omega) d).mpr (by omega)
  obtain ⟨n,e⟩ := h
  exact ⟨n,e.of_dvd (pow_dvd_pow _ (by omega))⟩

theorem reuse26 (j d : ℕ) : Attainable 26 (37^d) (17+1332*j) := by
  have h := (recovery26 (b:=17+1332*j) (by omega) d).mpr (by omega)
  obtain ⟨n,e⟩ := h
  exact ⟨n,e.of_dvd (pow_dvd_pow _ (by omega))⟩

set_option exponentiation.threshold 1500
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

theorem late_loss :
    Attainable 18 (19^2) 352 ∧ ¬Attainable 18 (19^3) 352 ∧
    Attainable 18 (19^3) 694 := by
  rw [depth2_18,third18 (b:=352) (by decide),third18 (b:=694) (by decide)]
  decide +kernel

theorem other_base (k b p : ℕ) (odd : Odd p) (ok : Nat.Coprime p k.factorial)
    (no : ∀ i : Fin p, ¬(along i.val k).2 ≡ 2^b [MOD p]) : ¬Attainable k p b := by
  rintro ⟨n,e⟩
  have eq : ways (n%p) k ≡ ways n k [MOD p] :=
    odd_repeat odd (by rw [cycle,ite_eq_left ok.gcd_eq_one];exact Nat.mod_modEq _ _)
  have h := no ⟨n%p,Nat.mod_lt _ odd.pos⟩
  rw [along_exact] at h
  exact h (eq.trans e)

theorem second_lens :
    ((∀ d, Attainable 22 (29^d) 818) ∧ ¬Attainable 22 37 818) ∧
    ((∀ d, Attainable 26 (37^d) 1349) ∧ ¬Attainable 26 61 1349) :=
  ⟨⟨reuse22 1,other_base _ _ _ (by decide) (by decide +kernel) (by decide +kernel)⟩,
   ⟨reuse26 1,other_base _ _ _ (by decide) (by decide +kernel) (by decide +kernel)⟩⟩

end Window.Menu
