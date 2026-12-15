import Later

/-! A physical control for the report experiment. At totals through
137 there is enough room to reduce the cost of the first five terms.
The instrument readings below are the original ones. -/
noncomputable section
namespace RingLab.Later
open Real Finset RingLab.FiniteWidth
open RingLab.Mixture hiding bill
open RingLab.Gauge hiding signed
open RingLab.Band hiding price
open RingLab.PressureMoments RingLab.Allowance

private theorem charge70 (r x : ℝ) : r*x ≤ 70*x^2 + r^2/280 := by
  linarith only [sq_nonneg (140*x-r)]

theorem short_series {b : ℝ} {m : ℕ → ℝ} {y : ℝ} (limit : b ≤ 137)
    (cost : ∀ k, (∑ j ∈ Finset.range k, m j^2) ≤ b/1000000)
    (rotation : m 0 ≤ b/2000000) (total : HasSum (term m (1/2)) y) :
    y < 0.0193 := by
  have upper : exp (1/2) < 1.649 := by
    rw [exp_half]
    exact (Real.sqrt_lt (exp_pos _).le (by norm_num)).mpr (by linarith [exp_one_lt_d9])
  have tr := hasSum_le (fun j => (abs_le.mp (wide_term (by linarith : b≤400) cost
    (by norm_num : (0:ℝ)≤1/2) (j+5))).2)
    (tail total 5) ((tail (series _) 5).mul_left 0.04)
  have field := cost 6
  norm_num [term,mass,sum_range_succ,Nat.factorial] at tr field
  linarith only [field,rotation,tr,limit,upper,sq_nonneg (m 0),charge70 (3/2) (m 1),
    charge70 (5/8) (m 2),charge70 (7/48) (m 3),charge70 (3/128) (m 4),charge70 (1/384) (m 5)]

private theorem crest137 {ι : Type} [Fintype ι] (c a : ι → ℝ) {b : ℝ}
    (ha : ∀ i, 0<a i) (limit : b ≤ 137)
    (cost : 256*well (g c a (1/2)) 1 ≤ b/1000000)
    (rotation : 16*turn (g c a (1/2)) 1 3 ≤ b/2000000) :
    amp (g c a (1/2)) 4 < 0.0193 * Band.crest := by
  have h := recover c a ha 4
  rw [show (4:ℝ)/8 = 1/2 by norm_num] at h
  rw [←first c a ha] at rotation
  have top := short_series limit (fun k => (budget c a ha k).trans cost) rotation h
  rw [amp,show √(4:ℝ)=2 by norm_num,ref_value]
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 < 64*exp (1/2)).le
  field_simp
  linarith

/-- The witness at 319 is a change of answer for OneTotal. The physical
band holds even without an update for every cap through 321. -/
theorem through321 {F : World} {p d : ℝ} {n : ℕ}
    (hp : 0 ≤ p) (hd : 0 ≤ d) (limit : p+2*d ≤ 137)
    (meter : reading 1 F ≤ (1+p/1000000)/256)
    (rotation : (1-d/1000000)/16 ≤ record 1 3 F)
    (cap : AtMost n F.val) (count : n ≤ 321) : Located F := by
  obtain ⟨cost,meas⟩ := to_marks meter rotation
  have low : (1-0.0193) * Band.crest < amp F.val 4 := by
    obtain ⟨ι,fi,c,a,ha,eq⟩ := realized_diff F
    rw [eq] at cost meas
    have h := crest137 c a ha limit cost (by linarith only [meas,hp])
    rw [← eq,signed,← show Band.crest = amp classic 4 from rfl] at h
    linarith only [h]
  apply WidthReader.band_of_rival
  intro q hq out
  have h : |amp F.val q| < amp F.val 4 := by
    apply lt_trans _ low
    rcases le_total q 144 with mid|late
    · have m := inside_twelve (by linarith : p+2*d ≤ 400) cost hq mid out
      linarith only [m,crest_pos]
    -- The second argument below parameterizes a numerical margin only.
    -- No measurement premise is changed by this substitution.
    let t := 14800 - 150*(p+2*d)
    have norm : load (p+2*d) t = 0.0193 := by unfold load t; ring
    have amount : margin (p+2*d) t = 980699 := by unfold margin t; ring
    have hn : (n:ℝ) ≤ 321 := by exact_mod_cast count
    have bound : 21747000*((n:ℝ)+1)*(p+2*d) ≤ margin (p+2*d) t ^ 2 := by
      rw [amount]
      have step := mul_le_mul (add_le_add hn (le_refl (1:ℝ))) limit
        (by positivity : 0 ≤ p+2*d) (by norm_num)
      linarith only [step]
    rw [← norm]
    exact tail_price cap cost (by positivity) (by linarith only [amount]) bound late
  rw [← squared F.val hq,← squared F.val (by norm_num : (0:ℝ)≤4),←sq_abs (amp F.val q)]
  exact (sq_lt_sq₀ (abs_nonneg _) ((abs_nonneg _).trans h.le)).mpr h

theorem compatible {F : World} {p d n : ℕ} (total : bill p d = 137)
    (meter : reading 1 F ≤ (1+(p:ℝ)/1000000)/256)
    (rotation : (1-(d:ℝ)/1000000)/16 ≤ record 1 3 F)
    (cap : AtMost n F.val) (count : n ≤ 321) : Located F := by
  unfold bill at total
  have limit : (p:ℝ)+2*d ≤ 137 := by exact_mod_cast total.le
  exact through321 (by positivity) (by positivity) limit meter rotation cap count

#print axioms short_series
#print axioms through321
#print axioms compatible
end RingLab.Later
