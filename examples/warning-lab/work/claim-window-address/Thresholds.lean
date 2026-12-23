import ReadFurther
namespace Window.Address

theorem depths16 : ExistsFrom 16 4 0 0 := by
  intro j _
  obtain ⟨r,_,g⟩ := keep_going (by decide) (by decide) simple16 j
  rw [zero_add] at g
  exact ⟨r,g⟩

theorem depths18 : ExistsFrom 18 4 5 6 :=
  attainable (by decide) (by decide) near18 slow18

theorem depths20 : ExistsFrom 20 4 4 5 :=
  attainable (by decide) (by decide) near20 linked20

theorem resolution16 {d L : ℕ} (dl : 7≤d) (ll : 8≤L) (B N : ℕ) :
    Decides 8 30 d L B N ↔ B≤max (3+L) (4+d) :=
  decide_depth resolves16 (by decide : 2*8<2*2^4) (by decide : 0≤0+1) (by omega)
    lift16 depths16 (decoder_clear ((limits16 d L N).mpr ⟨dl,ll⟩))

theorem resolution18 {L : ℕ} (ll : 9≤L) (d B N : ℕ) :
    Decides 9 11 d L B N ↔ B≤max L (d-2) := by
  have known : Clear 9 0 11 d L N := by
    intro i j _ _ _ _ e
    exact (together resolves18 _ _ _).mpr ⟨by simp [Nat.mod_one],e⟩
  rw [decide_depth resolves18 (by decide : 2*9<2*2^4) (by decide : 6≤5+1)
    (by omega) lift18 depths18 known]
  unfold depth
  omega

theorem resolution20 {d L : ℕ} (dl : 6≤d) (ll : 7≤L) (B N : ℕ) :
    Decides 10 27 d L B N ↔ B≤max (1+L) (d-1) := by
  rw [decide_depth resolves20 (by decide : 2*10<2*2^4) (by decide : 5≤4+1)
    (by omega) lift20 depths20 (decoder_clear ((limits20 d L N).mpr ⟨dl,ll⟩))]
  unfold depth
  omega

-- Arbitrarily late collisions remain when the branch or the
-- divisibility check is one place short. These are not actual hits.
theorem checkpoints (N : ℕ) :
    (Decides 8 30 32 8 36 N ∧ ¬Decides 8 30 32 8 37 N) ∧
    (Decides 9 11 36 9 34 N ∧ ¬Decides 9 11 36 9 35 N) ∧
    (Decides 10 27 40 7 39 N ∧ ¬Decides 10 27 40 7 40 N) := by
  rw [resolution16 (by decide) (by decide),resolution16 (by decide) (by decide),
    resolution18 (by decide),resolution18 (by decide),
    resolution20 (by decide) (by decide),resolution20 (by decide) (by decide)]
  decide

theorem any_failures (d L N : ℕ) :
    ¬Decoder 8 3 30 d 7 N ∧ ¬Decoder 8 3 30 6 L N ∧
    ¬Decoder 10 1 27 d 6 N ∧ ¬Decoder 10 1 27 5 L N := by
  simp only [limits16,limits20]
  omega

end Window.Address
