import Outcomes
namespace Window.FixedPair
open Window.Turn Window.K Window.PrimeBand Window.Warning

def onRow (n : ℕ) := depth (atRow count16 n) (atRow fit16 n)

variable {n x y d : ℕ}

theorem shift_tie {a v z w : ℤ} (h : Tied d a v)
    (u : a ≡ z [ZMOD ((17^d:ℕ):ℤ)]) (r : v ≡ w [ZMOD ((17^d:ℕ):ℤ)]) :
    Tied d z w := by
  obtain ⟨x,y,f,g,ne⟩ := h
  exact ⟨x,y,⟨f.1.trans u,f.2.trans r⟩,⟨g.1.trans u,g.2.trans r⟩,ne⟩

theorem row_test (deep : 0<d) (pair : Twin d x y) (n : ℕ) :
    d≤onRow n ↔ n ≡ x [MOD 17^d] ∨ n ≡ y [MOD 17^d] := by
  have apart : ¬ x ≡ y [MOD 17^d] := by
    intro e
    have h : x%17=y%17 := e.of_dvd (dvd_pow_self _ deep.ne')
    have := pair.1
    have := pair.2.1
    omega
  have good : Tied d (atRow count16 x) (atRow fit16 x) :=
    ⟨x,y,⟨Int.ModEq.refl _,Int.ModEq.refl _⟩,pair.2.2.symm,apart⟩
  rw [onRow,←exact_depth deep]
  constructor
  · intro h
    obtain ⟨a,e⟩ := (tied_iff deep).mp h
    obtain ⟨c,f⟩ := (tied_iff deep).mp good
    have u := zeros e
    have v := zeros f
    have both : Same (17^d) n x :=
      same_node a c (u.1.trans v.1.symm) (u.2.trans v.2.symm)
    rcases (twin_identity deep pair _ _).mp both with right|⟨right,_⟩|⟨right,_⟩
    · exact .inl right
    · exact .inl right
    · exact .inr right
  · intro h
    have same : Same (17^d) x n := by
      rcases h with e|e
      · exact automatic e.symm
      · exact pair.2.2.join (automatic e.symm)
    exact shift_tie good same.1 same.2

theorem just_below (deep : 0<d) (pair : Twin (d+1) x y)
    (eq : n ≡ x+17^d [MOD 17^(d+1)]) : onRow n=d := by
  have low : n ≡ x [MOD 17^d] :=
    (eq.of_dvd (Nat.pow_dvd_pow _ (Nat.le_succ d))).trans (Nat.add_mod_right _ _)
  have h := (row_test deep pair.lower n).mpr (Or.inl low)
  have high : ¬ d+1≤onRow n := by
    intro above
    rcases (row_test (Nat.succ_pos _) pair _).mp above with e|e
    · have u : x ≡ x+17^d [MOD 17^(d+1)] := e.symm.trans eq
      have v := (Nat.modEq_iff_dvd' (Nat.le_add_right x (17^d))).mp u
      rw [Nat.add_sub_cancel_left] at v
      have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<17)).mp v
      omega
    · have v := low.symm.trans (e.of_dvd (Nat.pow_dvd_pow _ (Nat.le_succ d)))
      have u : x%17=y%17 := v.of_dvd (dvd_pow_self _ deep.ne')
      have := pair.1
      have := pair.2.1
      omega
  omega

theorem residue_control (h : n ≡ 17 [MOD 23]) : ¬Extra n 16 := by
  intro hit
  obtain ⟨_,b,power⟩ := (power_iff _ _).mp hit
  have first := Window.Growing.mod_coprime (by decide : Odd 23)
    (by decide +kernel : Nat.Coprime 23 (16:ℕ).factorial) h
  rw [power,show ways 17 16=131071 by
    rw [show ways 17 16=(along 17 16).2 by rw [along_exact]];decide +kernel] at first
  have eq := Window.Growing.same_cycle (by decide : 2^11 ≡ 1 [MOD 23]) (Nat.mod_modEq b 11)
  have table : ∀ i : Fin 11, ¬2^i.val ≡ 131071 [MOD 23] := by decide +kernel
  exact table ⟨b%11,by omega⟩ (eq.trans first)

theorem choose_row (d z N : ℕ) :
    ∃ n>N, ¬ Extra n 16 ∧ n ≡ z [MOD 17^d] := by
  have cop := (by decide : Nat.Coprime 17 23).pow_left d
  obtain ⟨r,u,v⟩ := Nat.chineseRemainder cop z 17
  let a := r+17^d*23*(N+1)
  have same : a ≡ r [MOD 17^d*23] := Nat.add_mul_mod_self_left _ _ _
  have hi := Nat.le_mul_of_pos_left (N+1) (by positivity : 0<17^d*23)
  exact ⟨a,by unfold a;omega,residue_control ((same.of_dvd (dvd_mul_left _ _)).trans v),
    (same.of_dvd (dvd_mul_right _ _)).trans u⟩

theorem every_threshold (d N : ℕ) : ∃ n>N, ¬Extra n 16 ∧ onRow n=d := by
  by_cases z : d=0
  · subst d
    obtain ⟨n,late,miss,h⟩ := choose_row 1 0 N
    refine ⟨n,late,miss,?_⟩
    have g : ¬1≤onRow n := by
      rw [row_test (by decide) first_twin]
      change ¬(n%17=1 ∨ n%17=9)
      have a : n%17=0 := h
      omega
    omega
  obtain ⟨x,_,y,_,pair⟩ := one_twin (Nat.succ_pos d)
  obtain ⟨n,l,miss,h⟩ := choose_row (d+1) (x+17^d) N
  exact ⟨n,l,miss,just_below (by omega) pair h⟩

end Window.FixedPair
