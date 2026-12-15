import Reprice

/-! A different sufficient certificate using only the total. We keep
the old decision, including its exceptional bit, unchanged.
The new estimate follows the moment and width proof in AllowanceSeries
and AllowanceBand, with a different cost for the five moment squares. -/

noncomputable section
namespace RingLab.OneTotal

open Real Finset RingLab.FiniteWidth
open RingLab.Mixture hiding bill
open RingLab.Gauge hiding signed
open RingLab.Band hiding price
open RingLab.PressureMoments RingLab.Allowance CleanPeaches.CorpusReceipt

private theorem linear (r x : ℝ) : r*x ≤ 149.5*x^2 + r^2/598 := by
  linarith only [sq_nonneg (299*x-r)]

private theorem half_exp : exp (1/2) < 1.649 := by
  rw [exp_half]
  exact (Real.sqrt_lt (exp_pos _).le (by norm_num)).mpr (by linarith [exp_one_lt_d9])

/-- Saving half of one weighted ppm unit per unit of total covers even
the largest allowed turn shortfall, since the pressure allowance is nonnegative. -/
theorem crest_series_total {b : ℝ} {m : ℕ → ℝ} {y : ℝ}
    (limit : b ≤ 400)
    (cost : ∀ k, (∑ j ∈ range k, m j^2) ≤ b/1000000)
    (rotation : m 0 ≤ b/2000000)
    (total : HasSum (term m (1/2)) y) : y < load b 0 := by
  have tr := hasSum_le (fun j => (abs_le.mp (wide_term limit cost
    (by norm_num : (0:ℝ)≤1/2) (j+5))).2)
    (tail total 5) ((tail (series _) 5).mul_left 0.04)
  have field := cost 6
  norm_num [term,mass,sum_range_succ,Nat.factorial] at tr field
  unfold load
  linarith only [field,rotation,tr,half_exp,sq_nonneg (m 0),linear (3/2) (m 1),
    linear (5/8) (m 2),linear (7/48) (m 3),linear (3/128) (m 4),linear (1/384) (m 5)]

private theorem improved_crest {ι : Type} [Fintype ι] (c a : ι → ℝ) {b : ℝ}
    (ha : ∀ i, 0<a i) (limit : b ≤ 400)
    (cost : 256*well (g c a (1/2)) 1 ≤ b/1000000)
    (rotation : 16*turn (g c a (1/2)) 1 3 ≤ b/2000000) :
    amp (g c a (1/2)) 4 < load b 0 * Band.crest := by
  have h := recover c a ha 4
  rw [show (4:ℝ)/8 = 1/2 by norm_num] at h
  rw [←first c a ha] at rotation
  have upper := crest_series_total limit (fun k => (budget c a ha k).trans cost) rotation h
  rw [amp,show √(4:ℝ)=2 by norm_num,ref_value]
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 < 64*exp (1/2)).le
  field_simp
  linarith

/-- No assumption of a perfect turn is made. The same numerical margin
that the previous test assigned to a zero shortfall covers all splits. -/
theorem total_band {F : World} {p d : ℝ} {n : ℕ}
    (hp : 0 ≤ p) (hd : 0 ≤ d) (limit : p+2*d ≤ 400)
    (meter : reading 1 F ≤ (1+p/1000000)/256)
    (rotation : (1-d/1000000)/16 ≤ record 1 3 F)
    (cap : AtMost n F.val)
    (check : 21747000*((n:ℝ)+1)*(p+2*d) ≤ margin (p+2*d) 0 ^ 2) : Located F := by
  obtain ⟨cost,meas⟩ := to_marks meter rotation
  have low : (1-load (p+2*d) 0) * Band.crest < amp F.val 4 := by
    obtain ⟨ι,fi,c,a,ha,eq⟩ := realized_diff F
    rw [eq] at cost meas
    have h := improved_crest c a ha limit cost (by linarith only [meas,hp])
    rw [← eq,signed,← show Band.crest = amp classic 4 from rfl] at h
    linarith only [h]
  apply WidthReader.band_of_rival
  intro q hq out
  have h : |amp F.val q| < amp F.val 4 := by
    apply lt_trans _ low
    rcases le_total q 144 with r|r
    · apply lt_of_lt_of_le (inside_twelve limit cost hq r out)
      apply mul_le_mul_of_nonneg_right _ crest_pos.le
      unfold load
      linarith
    exact tail_price cap cost (by positivity) (by unfold margin; linarith) check r
  rw [← squared F.val hq,← squared F.val (by norm_num : (0:ℝ)≤4),←sq_abs (amp F.val q)]
  exact (sq_lt_sq₀ (abs_nonneg _) ((abs_nonneg _).trans h.le)).mpr h

/-- Reuse the existing arithmetic on the total. This defines a new predicate. -/
def accept (b : ℕ) (cap : Option ℕ) := covers b 0 cap

theorem sound_total {F : World} {p d : ℕ} {cap : Option ℕ}
    (meter : reading 1 F ≤ (1+(p:ℝ)/1000000)/256)
    (rotation : (1-(d:ℝ)/1000000)/16 ≤ record 1 3 F)
    (source : supplied F cap) (ok : accept (bill p d) cap = true) : Located F := by
  have use (n : ℕ) (a : AtMost n F.val) (h : fits n (bill p d) 0 = true) : Located F := by
    obtain ⟨b,c⟩ := Allowance.paid h
    unfold bill at b c
    norm_num only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero,mul_zero,add_zero] at b c
    exact total_band (by positivity) (by positivity) b meter rotation a c
  cases cap with
  | some n => exact use n source ok
  | none =>
    obtain ⟨ι,fi,c,a,h,r⟩ := F.property
    exact use (Fintype.card ι) ⟨ι,fi,c,a,le_rfl,h,r⟩ ((all_caps (bill p d) 0).mp ok _)

theorem preserves (p d n : ℕ) (h : fits n p d = true) :
    accept (bill p d) (some n) = true := by
  change fits n (bill p d) 0 = true
  rw [fits,decide_eq_true_eq] at h ⊢
  have t : bill (bill p d) 0 = bill p d := by simp [bill]
  simp only [t,price,free,Nat.sub_zero]
  exact ⟨h.1,h.2.trans (Nat.pow_le_pow_left (Nat.sub_le _ _) 2)⟩

/-- Exactly the union of old successes. The new analytic argument above
is essential to justify the union as a sound sufficient test. -/
theorem union_of_splits (n b : ℕ) :
    accept b (some n) = true ↔ ∃ p d, bill p d = b ∧ fits n p d = true := by
  constructor
  · exact fun h => ⟨b,0,by simp [bill],h⟩
  · rintro ⟨p,d,rfl,ok⟩
    exact preserves p d n ok

theorem every_cut {b c : ℕ} (row : (b,c) ∈ cuts) :
    accept b (some (boundary b 0 - 1)) = true := by
  obtain ⟨m,_,h,_⟩ := witness row
  exact (union_of_splits _ _).mpr ⟨_,_,m,h⟩

theorem all_caps_from_total :
    Decodes (fun u : ℕ × ℕ => bill u.1 u.2)
      (fun u => accept (bill u.1 u.2)) (fun _ => ()) :=
  ⟨fun data => accept data.val.1,fun _ => rfl⟩

theorem example_rows :
    fits 318 19 59 = true ∧ fits 318 17 60 = false ∧
    accept (bill 19 59) (some 318) = true ∧
    accept (bill 17 60) (some 318) = true ∧
    accept 137 (some 319) = false ∧ accept 137 none = false ∧
    accept 0 none = true := by decide

#print axioms crest_series_total
#print axioms total_band
#print axioms sound_total
#print axioms preserves
#print axioms union_of_splits
#print axioms every_cut
#print axioms all_caps_from_total
#print axioms example_rows
end RingLab.OneTotal
