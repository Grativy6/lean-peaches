import Meet

/- One mark chosen in advance must work for all admissible histories.
   The mark may depend on the stated disturbance limit, never the path. -/
noncomputable section
namespace Reading
open Flow Meet Edges Leaky ExamplePrice

def works (m d E t : ℝ) :=
  ∀ x y, output m d b x → output m d a y → Meter.Meets noise E x y t

def margin (E : ℝ) := Real.sqrt (noise/E)
def fixedCap (m E t : ℝ) :=
  min ((t-left-margin E)/up m) ((right-t-margin E)/down m)
def bestCap (m E : ℝ) := (right-left-2*margin E)/(up m+down m)
def midpoint (m d : ℝ) := (lower m d + upper m d)/2

theorem guard_pos {E : ℝ} (h : 0 < E) : 0 < margin E :=
  Real.sqrt_pos.mpr (div_pos (by linarith [currency.2.2.1]) h)

theorem clearance {E z : ℝ} (h : 0 < E) :
    (0 < z ∧ noise ≤ E*z^2) ↔ margin E ≤ z := by
  have p := guard_pos h
  have q : margin E ^ 2 = noise/E :=
    Real.sq_sqrt (div_nonneg (by linarith [currency.2.2.1]) h.le)
  rw [mul_comm E,← div_le_iff₀ h,← q]
  exact ⟨fun k => by nlinarith [k.1,k.2],fun l =>
    ⟨p.trans_le l,pow_le_pow_left₀ p.le l 2⟩⟩

theorem worst {m d E t : ℝ} (hm : allowed m) (hd : 0 ≤ d) (h : 0 < E) :
    works m d E t ↔ Meter.Meets noise E (lower m d) (upper m d) t := by
  rcases lt_or_ge d (radius m) with before|after
  · have hs : small d := ⟨hd,before.le.trans (range_ok hm).2⟩
    have p := endpoint hm hs
    refine ⟨fun read => read _ _ p.1 p.2,?_⟩
    intro k x y hx hy
    have n := nearest hm hs hx hy
    exact widen h.le k n.1 n.2
  · obtain ⟨x,l,r⟩ := (exact_tie hm hd).mpr after
    have no := not_lt_of_ge after
    exact iff_of_false (fun f => (lt_irrefl x) ((f x x l r).1.trans (f x x l r).2.1))
      (fun f => no ((distinct hm).mp (f.1.trans f.2.1)))

theorem two_sides {E x y t : ℝ} (h : 0 < E) :
    Meter.Meets noise E x y t ↔ margin E ≤ t-x ∧ margin E ≤ y-t := by
  rw [← clearance h,← clearance h]
  constructor
  · intro g
    exact ⟨⟨sub_pos.mpr g.1,g.2.2.1⟩,sub_pos.mpr g.2.1,g.2.2.2⟩
  · rintro ⟨⟨l,u⟩,r,v⟩
    exact ⟨sub_pos.mp l,sub_pos.mp r,u,v⟩

theorem fixed_iff {m d E t : ℝ} (hm : allowed m) (hd : 0 ≤ d) (h : 0 < E) :
    works m d E t ↔ d ≤ fixedCap m E t := by
  rw [worst hm hd h,two_sides h,fixedCap,le_min_iff,
    le_div_iff₀ (Flow.pos hm).1,le_div_iff₀ (Flow.pos hm).2,lower,upper]
  constructor <;> rintro ⟨l,r⟩ <;> constructor <;> linarith

theorem best_iff {m d E : ℝ} (hm : allowed m) (hd : 0 ≤ d) (h : 0 < E) :
    (∃ t, works m d E t) ↔ d ≤ bestCap m E := by
  rw [bestCap,le_div_iff₀ (add_pos (Flow.pos hm).1 (Flow.pos hm).2)]
  constructor
  · rintro ⟨t,ok⟩
    have p := (two_sides h).mp ((worst hm hd h).mp ok)
    unfold lower upper at p
    linarith [p.1,p.2]
  · intro g
    refine ⟨midpoint m d,(worst hm hd h).mpr ((two_sides h).mpr ?_)⟩
    unfold midpoint lower upper
    constructor <;> linarith

theorem best_works {m d E : ℝ} (hm : allowed m) (hd : 0 ≤ d) (h : 0 < E)
    (cap : d ≤ bestCap m E) : works m d E (midpoint m d) := by
  rw [worst hm hd h,two_sides h]
  rw [bestCap,le_div_iff₀ (add_pos (Flow.pos hm).1 (Flow.pos hm).2)] at cap
  unfold midpoint lower upper
  constructor <;> linarith

theorem gap_after_price {m E : ℝ} (hm : allowed m) (h : 0 < E) :
    bestCap m E < radius m := by
  rw [bestCap,radius,div_lt_div_iff_of_pos_right (add_pos (Flow.pos hm).1 (Flow.pos hm).2)]
  linarith [guard_pos h]

theorem twice (E : ℝ) : bestCap 0 E = 2 * bestCap 1 E := by
  unfold bestCap up down
  rw [show P + 1*N + (N + 1*P) = 2*(P + 0*N + (N + 0*P)) by ring]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem unchanged (d : ℝ) : midpoint 1 d = bestMark := by
  unfold midpoint lower upper up down bestMark
  ring

/-- Using every available pJ, after paying the two motions, is optimal. -/
def wallet (o c : ℝ) := Reset.credits
  (Reset.saved false 0 (fun _ => o) (fun _ => c)) 16

theorem total {o c : ℝ} :
    wallet o c = 68 * Bucket.bank Drain.speed 1 16 - (o+c)*Reset.weight false := by
  rw [wallet,Reset.net,sub_zero,Caps.power,Reset.cost_flat,Reset.cost_flat]
  ring

theorem can_pay {o c : ℝ} (_ho : 0 ≤ o) (hc : 0 ≤ c) (fit : o+c ≤ 68) :
    Reset.fixed false 0 o c (wallet o c) := by
  refine ⟨fun i _ => ?_,le_rfl⟩
  unfold Reset.saved Reset.afterOpen Reset.charged
  split <;> constructor <;> linarith

theorem funded_iff {m d o c : ℝ} (hm : allowed m) (hd : 0 ≤ d)
    (ho : 0 ≤ o) (hc : 0 ≤ c) (fit : o+c ≤ 68) (p : 0 < wallet o c) :
    (∃ E t, 0 < E ∧ Reset.fixed false 0 o c E ∧ works m d E t) ↔
      d ≤ bestCap m (wallet o c) := by
  constructor
  · rintro ⟨E,t,_,ok,w⟩
    have v : E ≤ wallet o c := ok.2
    refine (best_iff hm hd p).mp ⟨t,?_⟩
    intro x y hx hy
    have g := w x y hx hy
    exact ⟨g.1,g.2.1,g.2.2.1.trans (mul_le_mul_of_nonneg_right v (sq_nonneg _)),
      g.2.2.2.trans (mul_le_mul_of_nonneg_right v (sq_nonneg _))⟩
  · intro g
    exact ⟨_,_,p,can_pay ho hc fit,best_works hm hd p g⟩

end Reading
