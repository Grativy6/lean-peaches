import Window

/- u is the actuator's bound in *level units* at one unit of closing
   expenditure. Keep the opening tariff at three on each real movement.
   A single tariff c > 0 is used at all ten closures. -/
noncomputable section
namespace Damping
open Gentle Hill Window Edges Flow Meet

def ripple (u c : ℝ) := u/Real.sqrt c
def passes (m u c : ℝ) := 0 < c ∧ readable m 3 c (ripple u c)
def normalized (m u : ℝ) := u/radius m
def hardest (m : ℝ) := radius m * Real.sqrt (room pivot / K)

theorem normalized_pos {m u : ℝ} (hm : allowed m) (hu : 0 < u) :
    0 < normalized m u := div_pos hu (radius_pos hm)

theorem quietens {u c e : ℝ} (hu : 0 < u) (hc : 0 < c) (lt : c < e) :
    ripple u e < ripple u c :=
  div_lt_div_of_pos_left hu (Real.sqrt_pos.mpr hc) (Real.sqrt_lt_sqrt hc.le lt)

theorem invert {k x : ℝ} (hk : 0 < k) (hx : 0 < x) :
    ratio k (charge k x) = x := by
  have eq : charge k x = (k/x)^2 := (div_pow k x 2).symm
  rw [eq,ratio,Real.sqrt_sq (div_pos hk hx).le]
  field_simp

theorem target {m x u : ℝ} (hm : allowed m) (hu : 0 < u) (hx : 0 < x) :
    ripple u (charge (normalized m u) x) = radius m*x := by
  have p := invert (normalized_pos hm hu) hx
  conv_rhs => rw [← p]
  rw [ratio,← mul_div_assoc,show radius m * normalized m u = u from
    mul_div_cancel₀ _ (radius_pos hm).ne',ripple]

theorem passes_iff {m u c : ℝ} (hm : allowed m) (hu : 0 < u) (hc : 0 < c) :
    passes m u c ↔ fits (load (normalized m u)) (ratio (normalized m u) c) := by
  have e : radius m * normalized m u = u := mul_div_cancel₀ _ (radius_pos hm).ne'
  rw [passes,and_iff_right hc,← translates hm (normalized_pos hm hu) hc,e,ripple]

theorem mass : 0 < room pivot := by
  rw [value]
  exact mul_pos budget_pos (pow_pos peak.1 3)

theorem hardest_pos {m : ℝ} (hm : allowed m) : 0 < hardest m :=
  mul_pos (radius_pos hm) (Real.sqrt_pos.mpr (div_pos mass price_pos))

theorem below {m u : ℝ} (hm : allowed m) (hu : 0 < u) :
    load (normalized m u) ≤ room pivot ↔ u ≤ hardest m := by
  have e := Real.le_sqrt (normalized_pos hm hu).le (div_pos mass price_pos).le
  rw [load,mul_comm K,← le_div_iff₀ price_pos,← e,normalized,div_le_iff₀ (radius_pos hm),
    mul_comm _ (radius m),hardest]

/-- A test for whether any closing price can work at all. -/
theorem exists_iff {m u : ℝ} (hm : allowed m) (hu : 0 < u) :
    (∃ c, passes m u c) ↔ u ≤ hardest m := by
  rw [← below hm hu,value,← possible]
  constructor
  · rintro ⟨c,ok⟩
    exact ⟨_,(passes_iff hm hu ok.1).mp ok⟩
  · rintro ⟨x,h⟩
    have k := normalized_pos hm hu
    refine ⟨_,(passes_iff hm hu (cost_pos k h.1)).mpr ?_⟩
    rwa [invert k h.1]

theorem limit_load {m : ℝ} (hm : allowed m) :
    load (normalized m (hardest m)) = room pivot := by
  rw [normalized,hardest,mul_div_cancel_left₀ _ (radius_pos hm).ne',
    load,Real.sq_sqrt (div_pos mass price_pos).le,mul_div_cancel₀ _ price_pos.ne']

theorem one_price {m c : ℝ} (hm : allowed m) :
    passes m (hardest m) c ↔ c = charge (normalized m (hardest m)) pivot := by
  have h := hardest_pos hm
  have p := normalized_pos hm h
  have eq := limit_load hm
  rw [value] at eq
  constructor
  · intro ok
    have a := (passes_iff hm h ok.1).mp ok
    rw [eq,at_limit] at a
    rw [← a,in_units p ok.1]
  · intro e
    rw [e,passes_iff hm h (cost_pos p peak.1),invert p peak.1,eq,at_limit]

theorem twice : hardest 0 = 2 * hardest 1 := by
  unfold hardest
  rw [Meet.double]
  ring

theorem prices {m u l r : ℝ} (hm : allowed m) (hu : 0 < u)
    (lp : 0 < l) (rp : 0 < r)
    (band : ∀ x, fits (load (normalized m u)) x ↔ l ≤ x ∧ x ≤ r) (c : ℝ) :
    passes m u c ↔ charge (normalized m u) r ≤ c ∧ c ≤ charge (normalized m u) l := by
  have p := normalized_pos hm hu
  by_cases yes : 0 < c
  · rw [passes,and_iff_right yes,← interval hm p lp rp band c yes,
      normalized,mul_div_cancel₀ _ (radius_pos hm).ne',ripple]
  · exact iff_of_false (fun ok => yes ok.1) (fun h => yes ((cost_pos p rp).trans_le h.1))

theorem gentlest {m u l r : ℝ} (hm : allowed m) (hu : 0 < u)
    (lp : 0 < l) (lr : l ≤ r)
    (band : ∀ x, fits (load (normalized m u)) x ↔ l ≤ x ∧ x ≤ r) :
    let c := charge (normalized m u) l
    passes m u c ∧ ripple u c = radius m*l ∧
    ∀ e, passes m u e → e ≠ c → ripple u c < ripple u e := by
  have p := normalized_pos hm hu
  have u0 := lp.trans_le lr
  have h : charge (normalized m u) r ≤ charge (normalized m u) l := by
    rcases lr.eq_or_lt with eq|lt
    · rw [eq]
    · exact (price_falls p lp lt).le
  exact ⟨(prices hm hu lp u0 band _).mpr ⟨h,le_rfl⟩,target hm hu lp,
      fun e ok ne => quietens hu ok.1 (lt_of_le_of_ne ((prices hm hu lp u0 band e).mp ok).2 ne)⟩

theorem optimum_exists {m u : ℝ} (hm : allowed m) (hu : 0 < u) (h : u ≤ hardest m) :
    ∃ c, passes m u c ∧ ∀ e, passes m u e → e ≠ c → ripple u c < ripple u e := by
  obtain ⟨l,r,hp,x,y,_,_,_,band⟩ := bounded
    (mul_pos price_pos (sq_pos_of_pos (normalized_pos hm hu))) ((below hm hu).mpr h)
  have g := gentlest hm hu hp (x.trans y) band
  exact ⟨_,g.1,g.2.2⟩

end Damping
