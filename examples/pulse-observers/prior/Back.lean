import Drain

noncomputable section
namespace Back
open Leaky ExamplePrice Tubes Cross Bucket Drain

def goal (g h l u : ℕ) (x y : Box) : Bool :=
  decide (l ≤ (nextBox g h A x).l) && decide ((nextBox g h B y).u ≤ u)

def Witness (g : ℕ) (m E mark : ℝ) (t v : ℕ → ℝ) (n : ℕ) :=
  (∀ j, j < n → dim g t v j) ∧ 0 ≤ E ∧ E ≤ bank speed m n ∧
  Meter.Meets noise E (states g b v (n+1)) (states g a t (n+1)) mark

theorem from_boxes {g h l u n : ℕ} (law : lawful g h)
    (cert : check g h (goal g h l u) n point point = true)
    {m E mark : ℝ} (m0 : 0 ≤ m) (ep : 0 ≤ E)
    (money : E ≤ (n:ℝ) * (1 - n * (1-speed)) * (m*unitPrice))
    (margin : Meter.Meets noise E (rate u) (rate l) mark)
    {t v : ℕ → ℝ} (ht : wiggle h t) (hv : wiggle h v) : Witness g m E mark t v n := by
  obtain ⟨poor,x,y,good,inside⟩ := check_ok law ht hv (init g t v) cert
  rw [zero_add] at poor inside
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp good
  have cur := advance law ht hv inside
  have a1 : rate l ≤ states g a t (n+1) := by
    rw [rate,div_le_iff₀ scale_pos,mul_comm]
    exact (show (l:ℝ) ≤ (nextBox g h A x).l by exact_mod_cast of_decide_eq_true p).trans cur.1.1
  have b1 : states g b v (n+1) ≤ rate u := by
    rw [rate,le_div_iff₀ scale_pos,mul_comm]
    exact cur.2.2.trans (by exact_mod_cast of_decide_eq_true q)
  refine ⟨fun j hj => poor j (Nat.zero_le j) hj,ep,
    money.trans (bank_lower valid_split m0 n),b1.trans_lt margin.1,
    margin.2.1.trans_le a1,?_,?_⟩
  · exact margin.2.2.1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr margin.1.le) (by linarith) 2) ep)
  · exact margin.2.2.2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr margin.2.1.le) (by linarith) 2) ep)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem long_boxes :
    check 1000 2000000 (goal 1000 2000000 998469300000 997689900000) 248 point point =
    true := by decide +kernel

/-- Independent threshold movement up to two parts per million on each
    pulse. Discard every release. Save just 2 of each initial 68 units. -/
theorem back_249 {t v : ℕ → ℝ} (ht : wiggle 2000000 t) (hv : wiggle 2000000 v) :
    Witness 1000 2 0.2 0.99808 t v 248 := by
  refine from_boxes (by norm_num [lawful,S]) long_boxes (by norm_num) (by norm_num) ?_ ?_ ht hv
  · norm_num [speed,rate,splitRate,S,unitPrice,mc2,Rhythm.lo]
  · norm_num [Meter.Meets,noise,kB,rate,S]

set_option maxRecDepth 100000 in
theorem short_boxes :
    check 25 1000 (goal 25 1000 417812760000 417434730000) 16 point point =
    true := by decide +kernel

/-- A different finite slope, a different tolerance and the same losses.
    This time dissipate one of the guaranteed 68 on every pulse. -/
theorem back_17 {t v : ℕ → ℝ} (ht : wiggle 1000 t) (hv : wiggle 1000 v) :
    Witness 25 67 0.63 0.41762375 t v 16 := by
  refine from_boxes (by norm_num [lawful,S]) short_boxes (by norm_num) (by norm_num) ?_ ?_ ht hv
  · norm_num [speed,rate,splitRate,S,unitPrice,mc2,Rhythm.lo]
  · norm_num [Meter.Meets,noise,kB,rate,S]

theorem quiet_prices {g s m : ℝ} (hg : 0 ≤ g) (low : g ≤ 2)
    (hs : valid s) (loss : s ≤ 0.99941) (hm : 0 ≤ m ∧ m ≤ 68)
    (t : ℕ → ℝ) (n : ℕ) :
    let F := fun i => keep g (t i)
    bank s m n * (trace speed b F (n+1) - trace speed a F (n+1))^2 < 4*noise := by
  have h := bank_bounds hs hm loss n
  exact quiet_forever valid_split (by norm_num [rate,splitRate,S])
    (fun i => (gentle_iff hg (t i)).mpr low) (n+1) h.1 h.2

theorem spill_249 :
    trace speed a (fun _ => rim) 249 = 1 ∧ trace speed b (fun _ => rim) 249 = 1 := by
  have h : 0.99 ≤ speed := by norm_num [speed,rate,splitRate,S]
  exact ⟨rim_full h (by constructor <;> linarith [params.1,params.2.1]) 247,
         rim_full h (by constructor <;> linarith [params.2.2.1,params.2.2.2]) 247⟩

theorem no_wobble (h : ℕ) : wiggle h (fun _ => 1) := by
  intro i
  rw [sub_self,abs_zero,rate]
  exact div_nonneg (Nat.cast_nonneg _) scale_pos.le

theorem funded_and_charged :
    Witness 1000 2 0.2 0.99808 (fun _ => 1) (fun _ => 1) 248 ∧
    ∀ n, ¬ PaidCut.Seen speed speed n :=
  ⟨back_249 (no_wobble _) (no_wobble _),NoGift.contrast.2⟩

end Back
