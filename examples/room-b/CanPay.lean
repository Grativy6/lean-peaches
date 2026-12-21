import Credits

/- A decision test on the actual observed weights, with no search over
   extensions. This is a possibility theorem. The observations alone
   do not mandate spending any of the reserve. -/
noncomputable section
namespace CanPay
open Pattern Flow Units Reserve Report Credits Earned TwoEnds
variable {w : Rates} {N D b d : ℕ}

def funds (w : Rates) (N D d : ℕ) :=
  ∀ i, i≤N → (2:ℝ)^d ≤ D * w N i

theorem cost (a : Law w) (c : counted w (N+d+1) D) (live : 0<w (N+d+1) (N+d+1)) :
    ∀ i, i≤N → D*w (N+d+1) i + (2:ℝ)^d ≤ D*w N i := by
  have p : 0<(D:ℝ) := by exact_mod_cast c.1
  have one := Credits.unit c le_rfl live
  intro i l
  have bound := mul_le_mul_of_nonneg_left (Credits.pay a one i l) p.le
  have eq : (D:ℝ) * (2^d * (1/(D:ℝ))) = 2^d := by field_simp
  rwa [mul_add,eq] at bound

theorem necessary (a : Law w) (c : counted w (N+d+1) D)
    (live : 0<w (N+d+1) (N+d+1)) : funds w N D d := by
  intro i l
  exact le_trans (le_add_of_nonneg_left
    (mul_nonneg (Nat.cast_nonneg _) (a.nonneg _ i (by omega)))) (cost a c live i l)

theorem funded_iff (a : Law w) (c : counted w N D) :
    (∃ v, same w v N ∧ counted v (N+d+1) D ∧ 0<v (N+d+1) (N+d+1)) ↔
    funds w N D d := by
  constructor
  · rintro ⟨v,h,k,l⟩ i p
    rw [← h.2 N le_rfl _ p]
    exact necessary h.1 k l i p
  intro h
  obtain ⟨v,g,atEnd,move,_⟩ := counted_build a c h
  have pos := c.1
  exact ⟨v,g,atEnd,move.symm ▸ (by positivity : (0:ℝ)<1/D)⟩

theorem visible_iff (a : Law w) (c : counted w N D) :
    (∃ v, same w v N ∧ accepts v b N D) ↔
    funds w N D (b+2) ∧ (2:ℝ)^(b+2) < D*w N 0 := by
  have rew : N+b+2=N+(b+2) := by omega
  have pos := c.1
  constructor
  · rintro ⟨v,h,y⟩
    rw [bridge,rew] at y
    obtain ⟨_,k,q,l⟩ := y
    constructor
    · intro i p
      rw [← h.2 N le_rfl _ p]
      exact necessary h.1 k l i p
    rw [← h.2 N le_rfl 0 (Nat.zero_le _)]
    have atom := mul_pos (by exact_mod_cast pos : (0:ℝ)<D) q
    exact (lt_add_of_pos_left _ atom).trans_le (cost h.1 k l 0 (Nat.zero_le N))
  rintro ⟨f,quiet⟩
  obtain ⟨v,g,atEnd,move,old⟩ := counted_build a c f
  refine ⟨v,g,bridge.mpr ?_⟩
  rw [rew]
  refine ⟨g.1,atEnd,?_,move.symm ▸ (by positivity : (0:ℝ)<1/D)⟩
  exact pos_of_mul_pos_right ((sub_pos.mpr quiet).trans_eq (old 0 (Nat.zero_le _)).symm)
    (Nat.cast_nonneg D)

theorem light_only {i : ℕ} (m : light w N i) :
    funds w N D d ↔ (2:ℝ)^d ≤ D*w N i :=
  ⟨fun f => f i m.1,fun h r l =>
    h.trans (mul_le_mul_of_nonneg_left (m.2 r l) (Nat.cast_nonneg D))⟩

/-- Every possible end date for the observed table is tested with
    the same unit, not with a denominator chosen at that date. -/
theorem span {i : ℕ} (a : Law w) (c : counted w N D) (m : light w N i)
    {k : ℕ} (copies : D*w N i=k) :
    (∃ v, same w v N ∧ counted v (N+d+1) D ∧ 0<v (N+d+1) (N+d+1)) ↔
      2^d ≤ k := by
  rw [funded_iff a c,light_only m,copies]
  norm_cast

end CanPay
