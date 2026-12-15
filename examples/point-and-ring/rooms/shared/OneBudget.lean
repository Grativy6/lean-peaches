import SixTogether

/-! Connecting the two room results to a common price and the fluid clock. -/
noncomputable section
namespace RingLab.Shared
open Real TwoTones Finset ChargeClock

variable {U h J C a b ν t x : ℝ}

/-- There is a field with any requested v that vanishes at every mark
of any rotated regular hexagon. The amplitude of order two is free. -/
def disguise (v g : ℝ) : Signal :=
  ⟨0,-(v/2)*sin (6*g), (cos (6*g)-1)*v/2, 0,v⟩

theorem regular_blind (v g : ℝ) (i : ℕ) :
    value (disguise v g) (g+i*π/3) = 0 := by
  let t := g+i*π/3
  have e : sin (4*t)+sin (2*t-6*g)=0 := by
    rw [sin_add_sin, show (4*t+(2*t-6*g))/2=↑i*π by unfold t;ring,
      sin_nat_mul_pi, mul_zero,zero_mul]
  rw [sin_sub] at e
  change value (disguise v g) t = 0
  rw [frequencies]
  dsimp only [disguise]
  linear_combination (v/2)*e

theorem separate_lower (hu : 0<U) (hh : 0<h) {n m : ℕ}
    {p : Fin n → Probe.Circle} {j : Fin n → ℝ} {q k : Fin m → ℝ}
    {readV : (Fin m → ℝ) → ℝ}
    (hj : ∀ i, 0<j i) (hk : ∀ i, 0<k i)
    (cover : Probe.Reliable U (4*U) p (fun i => h/√(j i)))
    (resolve : SignOK U h q k readV) :
    70*h^2 < ((∑ i, j i) + (∑ i, k i))*U^2 := by
  have left := (Probe.six (E:=∑ i, j i) hu hh).mp ⟨n,p,j,hj,le_rfl,cover⟩
  rw [div_lt_iff₀ (by positivity)] at left
  have right : 16*h^2 < U^2 * ∑ i, k i := by
    by_contra! small
    obtain ⟨w,z,hw,hz,fw,fz⟩ := AngularPower.blind hh hu hk small q
    exact (lt_asymm ((resolve w 0 fw).1 hw) ((resolve z 0 fz).2 hz))
  linarith

def price : ℝ := ∑ i : Fin 6, (1/err i)^2

theorem price_eq (hu : 0<U) (h : ℝ) :
    (∑ i, spend U h i)*U^2 = price*h^2 := by
  rw [price,sum_mul,sum_mul]
  apply sum_congr rfl
  intro i _
  have := err_pos i
  unfold spend
  field_simp

theorem price_range : 54.54639 < price ∧ price < 54.54640 := by
  norm_num [price,Fin.sum_univ_succ,err]

def paid (C a ν b h t : ℝ) :=
    (∑ i, spend (level C a ν b t) h i) ≤ earned C a ν b t

theorem paid_iff (hc : C≠0) (ha : 0<a) (hv : 0<ν) (hb : 0<b) (h : ℝ) (ht : 0≤t) :
    paid C a ν b h t ↔
      price*h^2 ≤ earned C a ν b t * speedSq C (width a ν t) (b^2) := by
  have hp := level_pos hc ha hv hb ht
  rw [paid, ←mul_le_mul_iff_left₀ (pow_pos hp 2), price_eq hp, level_sq C ha hv hb ht]

/-- The target margins are matched to the reference local speed,
and all alternatives have the same external reference allowance. -/
theorem best_joint (hc : C≠0) (ha : 0<a) (hv : 0<ν) (hb : 0<b) (h : ℝ)
    (hx : x ∈ Set.Ioo 0 (min 4 (z a b))) (he : slope (z a b) x = 0) :
    (∃ t ≥ 0, paid C a ν b h t) ↔ paid C a ν b h (clock a ν b x) := by
  obtain ⟨pos,better⟩ := best_time ha hv hb hc hx he
  constructor
  · rintro ⟨t,ht,ok⟩
    rcases eq_or_ne t (clock a ν b x) with rfl|ne
    · exact ok
    exact (paid_iff hc ha hv hb h pos.le).mpr
      (((paid_iff hc ha hv hb h ht).mp ok).trans (better t ht ne).le)
  exact fun ok => ⟨_,pos.le,ok⟩

end RingLab.Shared
