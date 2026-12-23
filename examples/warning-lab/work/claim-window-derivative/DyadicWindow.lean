import Examples
noncomputable section
namespace Window.Derivative
open scoped Classical
open Window.K Window.Samples Window.Settling Window.Roots Window.Missing Finset

theorem two_cap (p : ℕ) : 2^p<2*2^p := by have := Nat.two_pow_pos p;omega

theorem two_response (p r : ℕ) : responds (2^p) p r := by
  simp [responds,Warning.Lift.response,zero_limit]

theorem two_full (p : ℕ) : locations (2^p) p=range (2^p) := by
  ext i
  constructor
  · intro h
    obtain ⟨_,_,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (ZMod.val_lt _)
  · intro h
    obtain ⟨_,r,e⟩ := response_root (Nat.two_pow_pos p) (two_cap p) (two_response p i)
    exact mem_image.mpr ⟨_,r,e.trans (Nat.mod_eq_of_lt (mem_range.mp h))⟩

theorem two_roots (p : ℕ) : (places (2^p)).card=2^p := by
  conv => rhs;rw [←card_range (2^p),←two_full p]
  symm
  exact card_image_of_injOn fun _ h _ t e =>
    one_per (Nat.two_pow_pos p) (two_cap p) h t e (two_response _ _)

theorem two_start (p : ℕ) : first (2^p)=p := by
  apply le_antisymm ((distinct_iff _ _).mp (by rw [two_full,two_roots,card_range]))
  let i := first (2^p)
  have le : locations (2^p) i ⊆ range (2^i) := by
    intro _ h
    obtain ⟨_,_,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (ZMod.val_lt _)
  have h := card_le_card le
  rw [(distinct_iff _ _).mpr le_rfl,two_roots,card_range] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h

theorem two_ready (p : ℕ) : Ready (2^p) p 0 0 := by
  refine ⟨Nat.two_pow_pos _,two_cap _,?_,by rw [two_start];omega,?_⟩
  · rw [Nat.add_zero,←no_extras (Nat.two_pow_pos p) p 0 0,two_full]
    apply Subset.antisymm (fun _ h => mem_range.mpr (small h))
    rw [←two_full]
    exact read_back _ _
  · exact fun _ _ => ⟨0,le_rfl,dyadic_stable p 0 _⟩

theorem two_radius {p : ℕ} {z : D} (r : z∈places (2^p)) (d : ℕ) :
    radiusBits (2^p) d z=p+d :=
  local_length (two_cap p) (Nat.two_pow_pos _) r (dyadic_stable p 0 _) (Nat.zero_le d)

theorem two_counts (p L d N : ℕ) :
    (support (2^p) L d N).card = 2^(min L p + (L-(p+d))) := by
  rcases le_total p L with le|le
  · rw [(two_ready p).count (Nat.zero_le d) le N]
    rw [min_eq_right le,pow_add]
    have f := sum_congr (s₁:=places (2^p)) (s₂:=places (2^p))
      (f:=fun z => 2^(L-radiusBits (2^p) d z)) (g:=fun _ => (2:ℕ)^(L-(p+d)))
      rfl (fun _ h => by rw [two_radius h])
    rw [f,sum_const,two_roots,smul_eq_mul]
  · have full : support (2^p) L d N=range (2^L) := by
      apply Subset.antisymm (fun _ h => mem_range.mpr (small h))
      intro i h
      rw [projection le]
      have m := mem_range.mp h
      have inside : i∈locations (2^p) p := by
        rw [two_full]
        exact mem_range.mpr (m.trans_le (Nat.pow_le_pow_right (by decide) le))
      exact mem_image.mpr ⟨i,read_back d N inside,Nat.mod_eq_of_lt m⟩
    rw [full,card_range]
    congr 1
    omega

theorem two_need (p L : ℕ) : need (2^p) L=L-p := by
  have hk := Nat.two_pow_pos p
  rcases le_total L p with low|high
  · have t := need_mono hk low
    have z : need (2^p) p≤0 := (two_ready p).clean
    omega
  have eq (d : ℕ) : need (2^p) L≤d ↔ L-p≤d := by
    rw [←no_extras hk L _ 0]
    have h := (distinct_iff (2^p) L).mpr (by rwa [two_start])
    rw [two_roots] at h
    have a := two_counts p L d 0
    rw [min_eq_right high] at a
    constructor
    · intro e
      rw [e,h] at a
      have b := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp a.ge
      omega
    · intro above
      rw [show L-(p+d)=0 by omega,Nat.add_zero] at a
      exact (eq_of_subset_of_card_le (read_back d 0) (a.trans h.symm).le).symm
  exact le_antisymm ((eq _).mpr le_rfl) ((eq _).mp le_rfl)

theorem two_window (p L d N : ℕ) :
    (support (2^p) L d N).card=(places (2^p)).card ↔ p≤L ∧ L≤p+d := by
  rw [two_counts,two_roots,Nat.pow_right_inj (by decide : 1<2)]
  omega

end Window.Derivative
