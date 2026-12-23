import OneStepAway
namespace Window.Growing
open Window.K Window.Warning Window.Meters

variable {k M m d b L t W a h f : ℕ}

theorem weaken {v n : ℕ} (dvd : v∣M) (e : Echo k M L n b) :
    Echo k v L n b := by
  obtain ⟨n,l,s,w,hi,modu,ne⟩ := e
  exact ⟨n,l,s,w,hi,modu.of_dvd dvd,ne⟩

theorem lift_view (full : Covers k m b (W+f)) :
    Covers k (2^f*m) b W := by
  intro L d cap
  rw [←mul_assoc,←pow_add]
  exact full _ _ (by omega)

-- A finite setup charge absorbs the fixed two-part. At rate zero use
-- attainability and the base construction directly, avoiding a subtraction shortcut.
theorem menu_rate (hk : 0<k) (hm : Odd m) (pos : 0<t) (den : 0<h) (f : ℕ) :
    Always k (2^f*m) t a h ↔ a*k≤h ∧ Available k m t := by
  constructor
  · rintro ⟨C,B,all⟩
    apply (classification hk hm pos den).mp
    refine ⟨C,B,?_⟩
    intro b high p L d cap
    obtain ⟨n,e⟩ := all b high p L d cap
    exact ⟨n,weaken (Nat.mul_dvd_mul_left _ (dvd_mul_left _ _)) e⟩
  · rintro ⟨slope,available⟩
    refine ⟨charge k m+f,k*(charge k m+f),?_⟩
    intro b high p
    have small : charge k m+f≤b/k :=
      (Nat.le_div_iff_mul_le hk).mpr (by rwa [Nat.mul_comm])
    have bound : a*b/h≤b/k := by
      apply (Nat.le_div_iff_mul_le hk).mpr
      apply (Nat.le_of_mul_le_mul_left _ den)
      have v := Nat.mul_le_mul_right k (Nat.div_mul_le_self (a*b) h)
      have u := Nat.mul_le_mul_right b slope
      nlinarith only [v,u]
    apply lift_view
    rw [low_budget hk hm (by omega)]
    exact (one_period hm).mpr available b p

theorem factor_view (hk : 0<k) (pos : 0<t) (den : 0<h) (hm : 0<M) :
    Always k M t a h ↔ a*k≤h ∧ Available k (oddTail M) t := by
  have odd : Odd (oddTail M) :=
    (Nat.coprime_ordCompl Nat.prime_two hm.ne').odd_of_left
  have full := menu_rate (a:=a) hk odd pos den (M.factorization 2)
  rwa [tail_eq] at full

theorem unbounded_choices (hk : 0<k) (pos : 0<M) (den : 0<h) :
    (∃ t, 0<t ∧ Always k M t a h) ↔ a*k≤h := by
  constructor
  · rintro ⟨t,pt,w⟩
    exact ((factor_view hk pt den pos).mp w).1
  · intro rate
    have odd := Nat.coprime_ordCompl Nat.prime_two pos.ne'
    let t := (oddTail M).totient
    have pt : 0<t := Nat.totient_pos.mpr odd.odd_of_left.pos
    exact ⟨t,pt,(factor_view hk pt den pos).mpr
      ⟨rate,(one_period odd.odd_of_left).mp (available_multiples k (Nat.ModEq.pow_totient odd))⟩⟩

end Window.Growing
