import Payout

/- Nominal inputs witness impossibility even for an ideal motion
   budget. The final-level meter may be recalibrated for each mask. -/
noncomputable section
namespace SourceRead
open Skip Tracks Reflow Payout ExamplePrice Tubes

def width (m : Mask) : ℝ :=
  match m.no15,m.no16 with
  | false,false => 0.000414
  | true,false => 0.000016179
  | false,true => 0.000017212
  | true,true => 0.0000006742

def floorPrice (m : Mask) : ℝ :=
  match m.no15,m.no16 with
  | false,false => 0.52
  | true,false => 342
  | false,true => 302
  | true,true => 197000

theorem small (m : Mask) : |quiet m true - quiet m false| ≤ width m := by
  obtain ⟨x,y⟩ := nominal_end m false
  obtain ⟨u,v⟩ := nominal_end m true
  rw [abs_le]
  rcases m with ⟨a,b⟩
  cases a <;> cases b <;>
    norm_num [exactBox,width,S] at x y u v ⊢ <;>
    constructor <;> linarith only [x,y,u,v]

theorem arithmetic (m : Mask) : floorPrice m * width m ^ 2 < 4*noise := by
  rcases m with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [width,floorPrice,noise,kB]

theorem required {x y k E : ℝ} {flip : Bool} (p : 0 ≤ E)
    (d : decision flip E k x y) : 4*noise ≤ E*(y-x)^2 := by
  cases flip
  · have h : Meter.Meets noise E x y k := d
    exact (Meter.midpoint (h.1.trans h.2.1) p).mp ⟨k,h⟩
  · have h : Meter.Meets noise E y x k := d
    rw [sub_sq_comm]
    exact (Meter.midpoint (h.1.trans h.2.1) p).mp ⟨k,h⟩

theorem any_mark {m : Mask} {E k : ℝ} {flip : Bool} (p : 0 ≤ E)
    (ok : decision flip E k (quiet m false) (quiet m true)) :
    floorPrice m < E := by
  by_contra! bad
  have h := pow_le_pow_left₀ (abs_nonneg _) (small m) 2
  rw [sq_abs] at h
  have c := mul_le_mul bad h (sq_nonneg _) (p.trans bad)
  exact (arithmetic m).not_ge ((required p ok).trans c)

theorem too_much {m : Mask} (skipped : m ≠ normal) :
    300 < floorPrice m := by
  rcases m with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [floorPrice,normal] at *

/-- Even if all prior credit survives, every actuator is free and
    pulse 17 lends the full current 68, the read still fails. -/
theorem even_every_pulse {m : Mask} (skipped : m ≠ normal)
    {E k : ℝ} {flip : Bool} (p : 0 ≤ E) (cash : E ≤ 17*68*unitPrice) :
    ¬ decision flip E k (quiet m false) (quiet m true) := by
  intro ok
  linarith only [cash,any_mark p ok,too_much skipped,Leaky.currency.2.1]

theorem skip_blocks {m : Mask} (h : m ≠ normal) : ¬ canRead m := by
  rintro ⟨v,E,k,flip,hv,p,buy,see⟩
  have a := includes_center hv m false
  have b := includes_center hv m true
  have g : decision flip E k (quiet m false) (quiet m true) :=
    see center still center still a b
  have u := (buy false center still a).trans (cash_cap hv m false center still)
  linarith only [any_mark p g,too_much h,u,free_cap.2]

theorem exact_iff (m : Mask) : canRead m ↔ m = normal := by
  exact ⟨fun yes => Classical.byContradiction fun h => skip_blocks h yes,
    fun eq => eq.symm ▸ baseline⟩

theorem verdicts :
    canRead normal ∧ ¬canRead only15 ∧ ¬canRead only16 ∧ ¬canRead both := by
  simp [exact_iff,normal,only15,only16,both]

theorem box_order (m : Mask) {a b : ℝ} (ha : holds (band m false) a)
    (hb : holds (band m true) b) : if m.no15 == m.no16 then b < a else a < b := by
  obtain ⟨x,y⟩ := ha
  obtain ⟨u,v⟩ := hb
  rcases m with ⟨i,j⟩
  cases i <;> cases j <;> norm_num [band,S] at x y u v ⊢ <;> linarith only [x,y,u,v]

/-- Allow an exact noiseless observation to check what information
    remains. In these boxes, skipping exactly one reverses the order. -/
theorem order (m : Mask) {t z s w : ℕ → ℝ}
    (ht : Travel.permitted t) (hz : errors 500 z)
    (hs : Travel.permitted s) (hw : errors 500 w) :
    if m.no15 == m.no16 then endLevel m true s w < endLevel m false t z
    else endLevel m false t z < endLevel m true s w := by
  exact box_order m (path m false ht hz).2 (path m true hs hw).2

end SourceRead
