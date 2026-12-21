import Returns

/- A half-ppb worked example. All decimal brackets are inequalities
   over the reals. A rounded closing price is not the exact witness. -/
noncomputable section
namespace HalfCap
open Ten Support Enclose Rival Gentle Frontier Change Ceiling Basket Returns
variable (s : Bounds)

theorem redistribute {x y : ℝ} (lo : s.e ≤ x) (lt : x < y) (hi : y ≤ s.q) :
    first s y < first s x ∧ cost (first s x) < cost (first s y) ∧ cost y < cost x := by
  have h := falling s lo lt hi
  unfold value wave at h
  rw [between s lo (lt.le.trans hi),between s (lo.trans lt.le) hi] at h
  have f : first s y < first s x := by
    by_contra! bad
    linarith only [h,mul_le_mul_of_nonneg_left bad ap.le,mul_lt_mul_of_pos_left lt dp]
  exact ⟨f,smaller (tail_pos.trans_le (firstOK s y).1) f,
    smaller (tail_pos.trans_le ((eOK s).1.trans lo)) lt⟩

theorem half_in : s.e < 0.5 ∧ 0.5 < s.q :=
  ⟨by linarith [s.least.2],by linarith [s.high.1]⟩

theorem bracket :
    0.31339890 ≤ first s 0.5 ∧ first s 0.5 ≤ 0.31339891 := by
  have below : B 3 ≤ total 0.31339890 0.5 := by
    have bound := bill_box (a:=0.31339890) (b:=0.5) (by norm_num) (by norm_num)
      (by norm_num) le_rfl le_rfl (by norm_num)
    exact base_bounds.2.1.le.trans (le_trans (by norm_num [loBill,loW,cost]) bound.1)
  have above : total 0.31339891 0.5 ≤ B 3 := by
    have bound := bill_box (a:=0.31339891) (b:=0.5) (by norm_num) (by norm_num)
      (by norm_num) le_rfl le_rfl (by norm_num)
    exact bound.2.trans (le_trans (by norm_num [hiBill,hiW,cost]) base_bounds.1.le)
  have eq := (spec s 0.5).2
  rw [between s (half_in s).1.le (half_in s).2.le] at eq
  have b : lateOK 0.5 := ⟨by linarith [tail_bounds.2],by norm_num⟩
  have p : earlyOK 0.31339890 := ⟨by linarith [tail_bounds.2],by norm_num⟩
  have a := firstOK s 0.5
  constructor
  · by_contra! h
    linarith only [early_drop (tail_pos.trans_le a.1) h p b,eq,below]
  · by_contra! h
    linarith only [early_drop (by norm_num : (0:ℝ)<0.31339891) h a b,eq,above]

theorem example_value :
    1280.9661 < value s 0.5 ∧ value s 0.5 < 1280.9662 := by
  have q := bracket s
  have v := wave_box (by norm_num) (by norm_num) q.1 (le_refl (0.5:ℝ)) q.2 le_rfl
  rw [value,between s (half_in s).1.le (half_in s).2.le]
  exact ⟨lt_of_lt_of_le (by norm_num [loW]) v.1,lt_of_le_of_lt v.2 (by norm_num [hiW])⟩

theorem prices :
    (2.5453355 < cost (first s 0.5) ∧ cost (first s 0.5) < 2.5453358) ∧
    cost (later s 0.5) = 1 ∧ cost Support.tail = 65 := by
  have lo := (bracket s).1
  have hi := (bracket s).2
  have a : 0 < first s 0.5 := by linarith
  have l : cost 0.31339891 ≤ cost (first s 0.5) := by
    rcases hi.eq_or_lt with h|h
    · rw [h]
    exact (smaller a h).le
  have h : cost (first s 0.5) ≤ cost 0.31339890 := by
    rcases lo.eq_or_lt with e|e
    · rw [e]
    exact (smaller (by norm_num) e).le
  rw [between s (half_in s).1.le (half_in s).2.le]
  exact ⟨⟨lt_of_lt_of_le (by norm_num [cost]) l,lt_of_le_of_lt h (by norm_num [cost])⟩,
    by norm_num [cost],last_paid⟩

theorem endpoints :
    (1426.5877 < value s s.e ∧ value s s.e < 1426.5879) ∧
    (1239.77255 < value s s.q ∧ value s s.q < 1239.77261) := by
  have a := wave_box (by norm_num) (by norm_num) s.least.1 s.least.1 s.least.2 s.least.2
  have b := wave_box (by norm_num) (by norm_num) s.low.1 s.high.1 s.low.2 s.high.2
  rw [floor_value,free_value s le_rfl]
  exact ⟨⟨lt_of_lt_of_le (by norm_num [loW]) a.1,lt_of_le_of_lt a.2 (by norm_num [hiW])⟩,
    lt_of_lt_of_le (by norm_num [loW]) b.1,lt_of_le_of_lt b.2 (by norm_num [hiW])⟩

theorem gain :
    0.77949 < (value s s.e - value s 0.5)/(value s s.e - value s s.q) ∧
    (value s s.e - value s 0.5)/(value s s.e - value s s.q) < 0.77950 := by
  obtain ⟨⟨p,q⟩,l,r⟩ := endpoints s
  obtain ⟨x,y⟩ := example_value s
  have g : 0 < value s s.e - value s s.q := by linarith
  rw [lt_div_iff₀ g,div_lt_iff₀ g]
  constructor <;> linarith

theorem one_ppb_apart : Possible 0.5 1281 ∧ ¬ Possible 0.5 1280 := by
  have v := example_value limits
  rw [exact_iff limits,exact_iff limits]
  exact ⟨⟨(half_in limits).1.le,by linarith [v.2]⟩,fun h => by linarith [h.2,v.1]⟩

end HalfCap
