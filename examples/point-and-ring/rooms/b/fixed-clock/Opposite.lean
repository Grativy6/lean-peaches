import Delayed
import DelayedPeak

/-! Same numbers at two clocks. The observed turn starts 21/16 after
the pressure and ends 77/16 after it. Only the common shift differs. -/
noncomputable section
namespace RingLab.Delayed
open Real RingLab.Mixture RingLab.Gauge RingLab.Band

def sheet (s : ℝ) (W : World) :=
  reading s W ≤ 1/256 ∧ 1/16 ≤ record (s+21/16) (s+77/16) W

def exactSheet (s : ℝ) (W : World) :=
  reading s W = 1/256 ∧ record (s+21/16) (s+77/16) W = 1/16

def forcesBand (s : ℝ) := ∀ W, sheet s W → Located W

theorem unit_price : price (21/16) (77/16) = 1 := by norm_num [price]

theorem possible {s : ℝ} (hs : 0≤s) (hx : s<21/16) :
    ∃ W, exactSheet s W := by
  have later : (21:ℝ)/16<77/16 := by norm_num
  refine ⟨candidate hx later (1/16),?_⟩
  have h := exact_record hs hx later (1/16)
  rw [unit_price] at h
  change reading s _ = _ ∧ angle s (21/16) (77/16) _ = _
  norm_num at h ⊢
  exact h

theorem to_sheet {s : ℝ} {W : World} (h : exactSheet s W) : sheet s W :=
  ⟨h.1.le,h.2.ge⟩

theorem read_profile {s : ℝ} {W : World} (hs : 0≤s) (hx : s<21/16)
    (h : sheet s W) {q : ℝ} (hq : 0<q) :
    W.val 3 q = (1/16)*kernel s (21/16) (77/16) 3 q := by
  apply recovered hs hx (by norm_num) (by norm_num) _ (by norm_num) hq
  rw [admitted,unit_price]
  norm_num
  exact h

theorem profile0 {W : World} (h : sheet 0 W) {q : ℝ} (hq : 0<q) :
    W.val 3 q = wave (5929/250000) (125/16) (448/8625) (15625/64009) q := by
  rw [read_profile le_rfl (by norm_num) h hq,wave,mul_sub,
    mul_assoc _ (exp _) (exp _),←exp_add]
  norm_num [kernel,g,masses,starts,Fin.sum_univ_succ,width,ω]
  ring_nf

theorem profile1 {W : World} (h : sheet 1 W) {q : ℝ} (hq : 0<q) :
    W.val 3 q = wave (5929/190096) (109/16) (448/5777) (106929/339889) q := by
  rw [read_profile (by norm_num) (by norm_num) h hq,wave,mul_sub,
    mul_assoc _ (exp _) (exp _),←exp_add]
  norm_num [kernel,g,masses,starts,Fin.sum_univ_succ,width,ω]
  ring_nf

private theorem same {W : World} {f : ℝ → ℝ}
    (h : ∀ q, 0<q → W.val 3 q=f q) {q : ℝ} (hq : 0≤q) :
    Mixture.speed (W.val 3) q = Mixture.speed f q := by
  rcases hq.eq_or_lt with e|p
  · rw [←e]
    simp [Mixture.speed]
  rw [Mixture.speed,Mixture.speed,h q p]

theorem profile_best {W : World} {f : ℝ → ℝ}
    (h : ∀ q, 0<q → W.val 3 q=f q) (pos : 0<f 1) :
    (∃ q, winner (W.val 3) q) ∧ ∀ q, winner (W.val 3) q → winner f q := by
  constructor
  · apply has_best
    rw [same h (by norm_num),Mixture.speed]
    positivity
  · intro q best
    refine ⟨best.1,fun x hx => ?_⟩
    rw [←same h hx,←same h best.1]
    exact best.2 x hx

private theorem lower0 : test (125/16) (448/8625) (15625/64009) 9 <
    2*(125/16)*(448/8625)*(15625/64009) := by
  have u : exp (1/2) < 1.65 := by
    rw [exp_half]
    exact (Real.sqrt_lt (exp_pos _).le (by norm_num)).mpr (by linarith [exp_one_lt_d9])
  have bound : exp (448/8625*9) < 1.65 :=
    (Real.exp_lt_exp.mpr (by norm_num : (448:ℝ)/8625*9 < 1/2)).trans u
  unfold test
  linarith only [bound]

private theorem upper1 : 2*(109/16)*(448/5777)*(106929/339889) <
    test (109/16) (448/5777) (106929/339889) 9 := by
  unfold test
  linarith only [add_one_le_exp (448/5777*9)]

theorem outside0 {W : World} (h : sheet 0 W) :
    (∃ q, winner (W.val 3) q) ∧ ∀ q, winner (W.val 3) q → 9<q := by
  have k := profile_best (fun _ hq => profile0 h hq)
    (wave_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  refine ⟨k.1,fun q best => ?_⟩
  exact (compare_mark (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (k.2 q best) (by norm_num : (125:ℝ)/16<9)).2.mpr lower0

theorem inside1 : forcesBand 1 := by
  intro W h
  have k := profile_best (fun _ hq => profile1 h hq)
    (wave_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  refine ⟨k.1,?_⟩
  intro q hq best
  have m := k.2 q ⟨hq,best⟩
  have lo := above (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) m
  exact ⟨by linarith only [lo.1],
    (compare_mark (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) m (by norm_num : (109:ℝ)/16<9)).1.mpr upper1⟩

theorem opposite :
    (∃ W, exactSheet 0 W) ∧ (∃ W, exactSheet 1 W) ∧ ¬forcesBand 0 ∧ forcesBand 1 := by
  have a := possible le_rfl (by norm_num : (0:ℝ)<21/16)
  refine ⟨a,possible (by norm_num) (by norm_num),?_,inside1⟩
  rintro claimed
  obtain ⟨W,w⟩ := a
  obtain ⟨q,best⟩ := (outside0 (to_sheet w)).1
  exact (outside0 (to_sheet w)).2 q best |>.not_ge
    ((claimed W (to_sheet w)).2 q best.1 best.2).2.le

/-- If pressure can increase by p and turn can decrease by d as fractions
of the displayed values, both readings constrain the same error. -/
theorem rounded_cost {W : World} {s p d : ℝ} (hs : 0≤s) (hx : s<21/16)
    (upper : reading s W ≤ (1+p)/256)
    (lower : (1-d)/16 ≤ record (s+21/16) (s+77/16) W) :
    well (W.val + (-(1/16:ℝ)) • kernel s (21/16) (77/16)) s ≤ (p+2*d)/256 := by
  rw [square hs hx (by norm_num) W.property,unit_price]
  change well W.val s ≤ _ at upper
  change _ ≤ angle s (21/16) (77/16) W.val at lower
  linarith only [upper,lower]

#print axioms unit_price
#print axioms possible
#print axioms to_sheet
#print axioms read_profile
#print axioms profile0
#print axioms profile1
#print axioms profile_best
#print axioms outside0
#print axioms inside1
#print axioms opposite
#print axioms rounded_cost
end RingLab.Delayed
