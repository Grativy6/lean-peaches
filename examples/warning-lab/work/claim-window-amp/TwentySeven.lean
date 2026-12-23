import Outside

namespace Window.Amp
open Window.Warning Window.Delay Window.K

def speaks (k n b : ℕ) (x : Clock) := n%x.modulus≤k → n%x.modulus ≡ b [MOD x.period]
instance (k n b : ℕ) (x : Clock) : Decidable (speaks k n b x) := by unfold speaks;infer_instance

def consistent (k n b : ℕ) := ∀ x, Valid k x → speaks k n b x

theorem consistent_at_hit {k n b : ℕ} (big : k ≤ b) (power : ways n k=2^b) :
    consistent k n b :=
  fun _ ok sm => clock_reading ok.1 ok.2.1 ok.2.2 (Nat.mod_modEq _ _).symm sm big power

theorem past_hit {k n : ℕ} (hk : 0<k) (late : 2*k+1<n) (ex : Extra n k) :
    consistent k n (exponent k n) := by
  obtain ⟨_,b,p⟩ := (power_iff _ _).mp ex
  have low := high_power hk late p
  rw [←price_fixed hk late p]
  exact consistent_at_hit (by omega) p

def controls : List Clock := [⟨1,1⟩,⟨11,10⟩,⟨13,12⟩,⟨23,11⟩]

theorem controls_valid :
    ∀ x∈controls, Valid 7 x ∧ 27%x.modulus≤7 := by decide +kernel

theorem exactly_these (x : Clock) :
    Valid 7 x ∧ 27%x.modulus≤7 ↔ x∈controls := by
  refine ⟨fun ⟨v,l⟩ => ?_,controls_valid x⟩
  have sm : x.modulus≤27 := le_of_not_gt (by
    intro gt
    rw [Nat.mod_eq_of_lt gt] at l
    omega)
  have rows : ∀ m : Fin 28, m.val.Coprime (7:ℕ).factorial →
      27%m.val≤7 → m.val ∈ controls.map Clock.modulus := by decide +kernel
  obtain ⟨y,m,h⟩ := List.mem_map.mp (rows ⟨x.modulus,Nat.lt_succ_of_le sm⟩ v.2.2 l)
  have ok := (controls_valid y m).1.1
  rw [h] at ok
  have eq := Nat.dvd_antisymm (tick_multiple ok v.1.2.1) (tick_multiple v.1 ok.2.1)
  have same : y=x := by cases y;cases x;congr
  exact same ▸ m

theorem twenty_seven (b : ℕ) :
    consistent 7 27 b ↔ b%660=565 := by
  have reduce : consistent 7 27 b ↔
      (5 ≡ b [MOD 10] ∧ 1 ≡ b [MOD 12] ∧ 4 ≡ b [MOD 11]) := by
    constructor
    · intro h
      have f := fun x m => h x (controls_valid x m).1 (controls_valid x m).2
      exact ⟨f ⟨11,10⟩ (by decide),f ⟨13,12⟩ (by decide),f ⟨23,11⟩ (by decide)⟩
    · rintro ⟨u,v,w⟩ x ok le
      have h := (exactly_these x).mp ⟨ok,le⟩
      simp only [controls,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl
      · simp [Nat.ModEq,Nat.mod_one]
      · exact u
      · exact v
      · exact w
  rw [reduce]
  unfold Nat.ModEq
  omega

theorem every_pair {k n b : ℕ} (h : consistent k n b) {x y : Clock}
    (a : Valid k x) (c : Valid k y) : disagrees k n x y=false := by
  apply Bool.eq_false_iff.mpr
  intro both
  simp only [disagrees,decide_eq_true_eq] at both
  obtain ⟨l,r,ne⟩ := both
  exact ne (((h x a l).of_dvd (Nat.gcd_dvd_left _ _)).trans
    ((h y c r).of_dvd (Nat.gcd_dvd_right _ _)).symm)

theorem agreed : consistent 7 27 565 ∧ ∀ b<565, ¬consistent 7 27 b := by
  exact ⟨(twenty_seven _).mpr (by decide),fun b l => by rw [twenty_seven];omega⟩

theorem too_large : ¬Extra 27 7 := by
  intro h
  obtain ⟨_,b,e⟩ := (power_iff _ _).mp h
  have q := price_range (by decide : 0<7) (by decide) e
  exact agreed.2 b (by omega) (consistent_at_hit (by omega) e)

theorem estimate :
    top 7 27=888030 ∧ exponent 7 27=20 ∧
    (∀ x∈controls, x.modulus≠1 → ¬speaks 7 27 20 x) ∧
    Window.Block.stop 3%28=0 ∧ 3*(7+1)<27 := by decide +kernel

theorem real_late : Extra 23 3 ∧ exponent 3 23=11 ∧ consistent 3 23 11 := by
  have h : Extra 23 3 := (three_iff _).mpr (.inr rfl)
  have price : exponent 3 23=11 := by decide +kernel
  exact ⟨h,price,price ▸ (past_hit (by decide) (by decide) h)⟩

end Window.Amp
