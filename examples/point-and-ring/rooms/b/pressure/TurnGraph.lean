import PressureTurn

/-! Consecutive turn readings can be added or reversed. Every edge
records an actual signed integral between its two times. -/
noncomputable section
namespace RingLab.Gauge
open Real Set RingLab.Mixture CleanPeaches.Layer

abbrev Time := Set.Ici (0:ℝ)

def endpoint (s : Time) : Time :=
  ⟨Axis.matchTime s.val,by change 0 ≤ 1+2*s.val; linarith [show 0≤s.val from s.property]⟩

theorem join (F : World) (a b c : Time) :
    record a b F + record b c F = record a c F :=
  intervalIntegral.integral_add_adjacent_intervals
    (integrable_turn F.property a.property b.property)
    (integrable_turn F.property b.property c.property)

def packet (R : Time → Time → Prop) (F : World) (e : {p : Time × Time // R p.1 p.2}) :=
  record e.val.1 e.val.2 F

theorem chain {R : Time → Time → Prop} {F G : World} (h : packet R F = packet R G)
    {s t : Time} (path : Relation.EqvGen R s t) : record s t F = record s t G := by
  induction path with
  | rel a b e => exact congrFun h ⟨(a,b),e⟩
  | refl a => simp [record,turn]
  | symm a b _ ih =>
    have hf : record a a F = 0 := by simp [record,turn]
    have hg : record a a G = 0 := by simp [record,turn]
    linarith only [join F a b a, join G a b a, hf, hg, ih]
  | trans a b c _ _ hab hbc =>
    rw [←join F a b c,←join G a b c,hab,hbc]

theorem connected {R : Time → Time → Prop} (s : Time)
    (path : Relation.EqvGen R s (endpoint s)) :
    Permits (packet R) (reading s.val) peak original := by
  intro F data p
  apply same_peak s.property F p.le
  have line := chain data path
  change record s.val (Axis.matchTime s.val) F =
    record s.val (Axis.matchTime s.val) original at line
  rw [line,(standard s.property).2,abs_of_pos]
  have : 0 ≤ s.val := s.property
  unfold widthAt; positivity

def two (F : World) := (record 1 (5/2) F,record (3/2) 3 F)
def three (F : World) := (two F,record (3/2) (5/2) F)

theorem overlap_rule (F : World) :
    record 1 3 F = (two F).1+(two F).2-record (3/2) (5/2) F := by
  have h₁ : record 1 (3/2) F + record (3/2) (5/2) F = record 1 (5/2) F :=
    join F ⟨1,by norm_num⟩ ⟨3/2,by norm_num⟩ ⟨5/2,by norm_num⟩
  have h₂ : record 1 (3/2) F + record (3/2) 3 F = record 1 3 F :=
    join F ⟨1,by norm_num⟩ ⟨3/2,by norm_num⟩ ⟨3,by norm_num⟩
  simp only [two]
  linarith

theorem extra_edge : Permits three (reading 1) peak original := by
  intro F data p
  apply same_peak (by norm_num) F p.le
  have h : record 1 3 F = record 1 3 original := by
    have a := congrArg Prod.fst data
    have b := congrArg Prod.snd data
    change two F = two original at a
    change record (3/2) (5/2) F = record (3/2) (5/2) original at b
    rw [overlap_rule F,overlap_rule original,a,b]
  have m : Axis.matchTime 1 = 3 := by norm_num [Axis.matchTime]
  rw [m,h,←m,(standard (by norm_num : (0:ℝ)≤1)).2]
  norm_num [widthAt]

#print axioms chain
#print axioms connected
#print axioms extra_edge
end RingLab.Gauge
