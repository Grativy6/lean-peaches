import Personal

/- The proposed plan compares against arbitrary legal prices. We only
   need a rival to survive the earlier 100-ppb guarded subset. -/
noncomputable section
namespace Compare
open Personal Ten Support Gentle Basket ExamplePrice Drain

theorem decreasing {x y : ℝ} (p : 0 < x) (lt : x < y) :
    Support.slope y < Support.slope x := by
  have w := pow_lt_pow_left₀ lt p.le (by decide : (3:ℕ) ≠ 0)
  exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)

theorem clipped_line {i : ℕ} {v h : ℕ → ℝ} (p : legal v) (e : honors v h)
    (k : live i) {x : ℝ} (l : Support.tail ≤ x) (u : x ≤ 2) :
    let y := min (max Support.tail (h i)) x
    Support.slope x * (y-cap v i) ≤ cost (v i) - cost y := by
  intro y
  have r : 0 < y := tail_pos.trans_le (le_min (le_max_left _ _) l)
  have s : y ≤ x := min_le_right _ _
  refine le_trans ?_ (even_huge r (s.trans u) (p i).1)
  rcases s.eq_or_lt with same|lt
  · rw [same];exact le_rfl
  have b : y = max Support.tail (h i) :=
    min_eq_left (le_of_not_ge (fun q => lt.not_ge (le_min q le_rfl)))
  have low : cap v i ≤ y := by
    rw [b]
    exact (min_le_left _ _).trans ((e i k).trans (le_max_right _ _))
  exact mul_le_mul_of_nonneg_right (decreasing r lt).le (sub_nonneg.mpr low)

theorem early_price {v h : ℕ → ℝ} (p : legal v) (e : honors v h)
    {x : ℝ} (z : zone x) :
    rate x * 576 * (early (level h x) - early (cap v)) ≤
      unitPrice * (early (tariff v) - early (tariff (level h x))) := by
  have term (i j : ℕ) (k : live i) (y : i < 14) :
      speed^j * (unitPrice * (Support.slope x * (level h x i - cap v i))) ≤
      speed^j * (unitPrice * (cost (v i)-cost (level h x i))) := by
    have b := clipped_line p e k z.1 (by linarith [z.2])
    rw [show level h x i = min (max Support.tail (h i)) x by
      simp [level,show i ≠ 14 by omega,show i ≠ 15 by omega,show i ≠ 16 by omega]]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b Ten.price_pos.le)
      (pow_nonneg speed_pos.le j)
  unfold rate early tariff
  linarith only [term 1 15 (by unfold live;decide) (by decide),
    term 3 13 (by unfold live;decide) (by decide),term 5 11 (by unfold live;decide) (by decide),
    term 7 9 (by unfold live;decide) (by decide),term 9 7 (by unfold live;decide) (by decide),
    term 11 5 (by unfold live;decide) (by decide),term 13 3 (by unfold live;decide) (by decide)]

theorem late_price {v h : ℕ → ℝ} (p : legal v) (e : honors v h)
    {x : ℝ} (z : zone x) :
    rate x * 24 * (late (level h x)-late (cap v)) ≤
      unitPrice * (late (tariff v) - late (tariff (level h x))) := by
  have l : Support.tail ≤ scale*x :=
    le_trans (by linarith : Support.tail ≤ 1*Support.tail)
      (mul_le_mul (by linarith [scale_box.1]) z.1 tail_pos.le scale_pos.le)
  have u : scale*x ≤ 2 := by
    linarith [mul_le_mul scale_box.2 z.2 (tail_pos.le.trans z.1) (by norm_num)]
  have term (i j : ℕ) (k : live i) (y : i=14 ∨ i=15) :
      speed^j * (unitPrice * (Support.slope (scale*x) * (level h x i - cap v i))) ≤
      speed^j * (unitPrice * (cost (v i)-cost (level h x i))) := by
    rw [show level h x i = min (max Support.tail (h i)) (scale*x) by
      simp [level,y,show i ≠ 16 by omega]]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (clipped_line p e k l u) Ten.price_pos.le) (pow_nonneg speed_pos.le j)
  rw [Rival.match_slope (show (scale*x)^3=24*x^3 by rw [mul_pow,scale_cube])]
  unfold late tariff
  linarith only [term 14 2 (by unfold live;decide) (by decide),
    term 15 1 (by unfold live;decide) (by decide)]

theorem motion {v h : ℕ → ℝ} (p : legal v) (e : honors v h)
    {x : ℝ} (z : zone x) :
    rate x * (W h x - spread (cap v)) ≤ spend v - spend (level h x) := by
  have t : level h x 16 ≤ cap v 16 := by
    rw [show level h x 16 = Support.tail by simp [level]]
    exact minimum (p 16).1 (p 16).2
  have xp := tail_pos.trans_le z.1
  have rp : 0 ≤ rate x := by
    unfold rate Support.slope
    have w := Ten.price_pos
    positivity
  unfold W spread spend
  have l := early_price p e z
  have r := late_price p e z
  linarith only [l,r,mul_le_mul_of_nonneg_left t rp]

theorem bill_eq (w : ℝ) : bill w = 4*J*cost (halfGap-w) := by
  unfold bill cost
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
  ring

theorem strict_meter {x y : ℝ} (hx : x < halfGap) (hy : y < halfGap)
    (ne : y ≠ x) : meterRate x * (y-x) < bill y - bill x := by
  have b := Returns.strict_line (sub_pos.mpr hx) (sub_pos.mpr hy)
    (show halfGap-y ≠ halfGap-x by intro t; apply ne; linarith)
  rw [bill_eq,bill_eq,meterRate]
  linarith only [mul_lt_mul_of_pos_left b (mul_pos (by norm_num : (0:ℝ)<4) Ten.noise_pos)]

theorem support {v h : ℕ → ℝ} (p : reads v) (e : honors v h) {x : ℝ} (z : zone x) :
    T h x + change h x * (W h x-spread (cap v)) ≤ B 3 := by
  have m := motion p.1 e z
  obtain ⟨b,c⟩ := necessary p
  have l : meterRate (W h x) * (spread (cap v)-W h x) ≤
      bill (spread (cap v)) - bill (W h x) := by
    by_cases eq : spread (cap v) = W h x
    · simp [eq]
    exact (strict_meter (inside h z) b eq).le
  unfold T change
  linarith only [m,c,l]

theorem bound {h : ℕ → ℝ} {x : ℝ} (z : zone x) (pay : T h x = B 3)
    (pos : 0 ≤ change h x) {v : ℕ → ℝ} (p : reads v) (e : honors v h) :
    W h x ≤ spread (cap v) := by
  by_contra! lt
  obtain ⟨b,c⟩ := necessary p
  have k := mul_nonneg pos (sub_nonneg.mpr lt.le)
  have m := motion p.1 e z
  have w := strict_meter (inside h z) b lt.ne
  unfold T at pay
  unfold change at k
  linarith only [m,c,k,pay,w]

theorem best {h : ℕ → ℝ} (fl : floorOK h) {x : ℝ} (z : zone x)
    (pay : T h x = B 3) (pos : 0 ≤ change h x) :
    optimal h (W h x) := by
  refine ⟨realized h fl z pay.le,?_⟩
  rintro y ⟨v,p,e,g⟩
  exact (bound z pay pos p e).trans (must_cover p.1 g)

end Compare
