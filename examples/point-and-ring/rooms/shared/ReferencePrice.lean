import ReferenceOptimum

/-! Combine the paid calibration bound with Room B's exact sign reader.
R is reserved for a reference. The remaining energy powers all wave probes.
The old bound can always be kept. All angles in this file are radians. -/
noncomputable section
namespace RingLab.Reference
open Real Set RingLab.Frame
variable {V W d h σ B x y z R : ℝ}

def Possible (V W x h σ B : ℝ) :=
  Funded V W x h B ∨
  ∃ R : ℝ, 0<R ∧ R<B ∧ Funded V W (min x (σ/√R)) h (B-R)

theorem refund (σ : ℝ) (hs : 0<σ) (hr : 0<R) : fee σ (σ/√R) = R := by
  rw [fee,div_pow,sq_sqrt hr.le]
  field_simp

theorem tolerance (hs : 0<σ) (hd : 0<d) : σ/√(fee σ d) = d := by
  rw [fee,←div_pow, sqrt_sq (by positivity)]
  field_simp

theorem live_margin (hw : 0≤W) (h : 0<effective V W d) :
    d < π/8 ∧ 0<margin V W d := by
  rcases lt_or_ge d (π/8) with l|r
  · rw [effective,min_eq_left l.le] at h
    exact ⟨l,h⟩
  rw [effective,min_eq_right r,end_margin] at h
  linarith

theorem more_precise (hv : 0<V) (hw : 0≤W) (hh : 0<h)
    (hx : 0≤x) (hd : x≤d) (hb : 0<B)
    (paid : Funded V W d h B) : Funded V W x h B := by
  obtain ⟨live,ok⟩ := (price hv hw (hx.trans hd) hh hb).mp paid
  have more : effective V W d ≤ effective V W x :=
    (fall hv hw).antitoneOn
      ⟨le_min hx (by positivity),min_le_right ..⟩
      ⟨le_min (hx.trans hd) (by positivity),min_le_right ..⟩ (min_le_min_right _ hd)
  exact (price hv hw hx hh hb).mpr ⟨live.trans_le more,ok.trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ live.le more _) hb.le)⟩

theorem split (hv : 0<V) (hw : 0≤W) (hh : 0<h) (hs : 0<σ)
    (hx : 0≤x) (op : Opt V W h σ d) :
    Possible V W x h σ B ↔ Funded V W x h B ∨ bill V W h σ d < B := by
  constructor
  · rintro (yes|⟨r,p,lt,paid⟩)
    · exact Or.inl yes
    rcases le_total x (σ/√r) with l|l
    · rw [min_eq_left l] at paid
      obtain ⟨n,t,J,pos,sum,good⟩ := paid
      exact Or.inl ⟨n,t,J,pos,sum.trans (by linarith),good⟩
    rw [min_eq_right l] at paid
    have pp : 0<σ/√r := by positivity
    obtain ⟨live,ok⟩ := (price hv hw pp.le hh (sub_pos.mpr lt)).mp paid
    obtain ⟨hi,safe⟩ := live_margin hw live
    rw [effective,min_eq_left hi.le] at ok
    have h1 : bill V W h σ (σ/√r) < B := by
      rw [bill,refund _ hs p,add_comm,←lt_sub_iff_add_lt,div_lt_iff₀ (by positivity)]
      exact ok
    right
    rcases eq_or_ne (σ/√r) d with e|ne
    · rwa [← e]
    exact lt_trans (minimal hv hw hh op ⟨⟨pp,hi⟩,safe⟩ ne) h1
  rintro (yes|enough)
  · exact Or.inl yes
  have pos := op.1.1.1
  have m := op.1.2
  have r : 0<fee σ d := by unfold fee;positivity
  rw [bill,add_comm,←lt_sub_iff_add_lt] at enough
  have b := lt_trans (by positivity : 0<16*h^2/(margin V W d)^2) enough
  refine Or.inr ⟨fee σ d,r,sub_pos.mp b,?_⟩
  rw [tolerance hs pos]
  apply more_precise hv hw hh (le_min hx pos.le) (min_le_right ..) b
  rw [price hv hw pos.le hh b,effective,min_eq_left op.1.1.2.le]
  exact ⟨m,(div_lt_iff₀ (by positivity)).mp enough⟩

end RingLab.Reference
