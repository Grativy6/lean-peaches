import QuietControls
import CleanPeaches.Translation.Permits

/-! Two unforced plane solutions can have identical two-time energy bills
and identical velocity on any prescribed finite list of circles at time 3.
Even on the reference record, the radius of maximum speed remains open. -/
noncomputable section
namespace RingLab.Mixture
open Real Set CleanPeaches.Layer

theorem nudge {F G : Flow} (f : Realized F) (g : Realized G)
    (e : 0<overlap G 0) (t : 0<overlap G 3) :
    ∃ k : ℝ, 0<overlap (F+k • G) 0 ∧ 0<overlap (F+k • G) 3 := by
  let k := max (-overlap F 0/overlap G 0) (-overlap F 3/overlap G 3) + 1
  have a : -overlap F 0 / overlap G 0 < k := (le_max_left ..).trans_lt
    (lt_add_one _)
  have b : -overlap F 3 / overlap G 3 < k := (le_max_right ..).trans_lt
    (lt_add_one _)
  refine ⟨k,?_,?_⟩
  · rw [mixed_overlap f g le_rfl]
    linarith [(div_lt_iff₀ e).mp a]
  rw [mixed_overlap f g (by norm_num)]
  linarith [(div_lt_iff₀ t).mp b]

theorem at_three : classic 3=ω 1 8 := by
  unfold classic
  rw [show width 2 (1/2) 3=8 by norm_num [width]]

/-- S lists squared radii. The viscosity, times and reference are fixed.
The alternative may depend on S. Readings use exact real arithmetic. -/
theorem hidden_peak (S : Finset ℝ) :
    ∃ F : Flow, Realized F ∧ energyAt F 0 = energyAt classic 0 ∧
      energyAt F 3 = energyAt classic 3 ∧ Record S (classic 3) (F 3) ∧
      F 3 4=classic 3 4 ∧ ¬PeakAtFour (F 3) := by
  classical
  let T := insert (4:ℝ) S
  have h4 : (4:ℝ)∈T := Finset.mem_insert_self ..
  obtain ⟨B,b,hid,_,m,slope,ne⟩ := null_profile T
  obtain ⟨F,f,at3⟩ := lift_slice b
  obtain ⟨⟨P,p,p0,p3⟩,⟨H,h,h0,h3⟩⟩ := controls T h4
  obtain ⟨k,x,y⟩ := nudge f p.flow p0 p3
  obtain ⟨r,s,nonzero,e₀,e₃⟩ := choose_direction (plus f (times k p.flow)) h.flow x y h0 h3
  let W := F + k • P + r • H
  have z (q : ℝ) (hq : q∈T) : W 3 q = 0 := by
    simp [W,at3,hid q hq,p.hidden q hq,h.hidden q hq]
  have d : HasDerivAt (W 3) m 4 := by
    rw [←at3] at slope
    have u := (slope.fun_add (p.flat.const_mul k)).fun_add (h.flat.const_mul r)
    rw [mul_zero,mul_zero,add_zero,add_zero] at u
    exact u
  have flow : Realized W := plus (plus f (times k p.flow)) (times r h.flow)
  refine ⟨classic+s • W,plus realized_classic (times s flow),e₀,e₃,?_,?_,?_⟩
  · intro x y a
    simp [z _ (Finset.mem_insert_of_mem a)]
  · simp [z 4 h4]
  change ¬PeakAtFour (fun q => classic 3 q + s * W 3 q)
  rw [at_three]
  exact detected s nonzero (z 4 h4) d ne

abbrev World := {F : Flow // Realized F}
def original : World := ⟨classic,realized_classic⟩
def measured (S : Finset ℝ) (F : World) (p : {p : ℝ × ℝ // p.1^2+p.2^2 ∈ S}) :=
  let x := p.val.1
  let y := p.val.2
  (-y*F.val 3 (x^2+y^2),x*F.val 3 (x^2+y^2))
def bills (F : World) := (energyAt F.val 0, energyAt F.val 3)
def peak (F : World) := PeakAtFour (F.val 3)

theorem still_open (S : Finset ℝ) :
    OpenAt (measured S) bills peak original ∧
    ¬CleanPeaches.CorpusReceipt.Decodes (measured S) peak bills := by
  obtain ⟨F,f,e₀,e₃,agree,_,no⟩ := hidden_peak S
  refine that_does_not_follow (x:=original) (y:=⟨F,f⟩) ?_ ?_ ?_ no
  · funext q
    exact agree q.val.1 q.val.2 q.property
  · exact Prod.ext e₀.symm e₃.symm
  change PeakAtFour (classic 3)
  rw [at_three];exact reference_peak

end RingLab.Mixture
