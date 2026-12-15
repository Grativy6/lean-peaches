import TurnGraph
import BandMargin

/-! A pressure upper bound is a one-sided turn inequality, with equality
forcing the full reference. A directed path back suffices for equality. -/
noncomputable section
namespace RingLab.Withdraw
open Real Set RingLab.Mixture RingLab.Gauge RingLab.Band

def bound (F : World) (a b : Time) :=
  record a b F ≤ record a b original

def arc (P : Time → Prop) (W : Time → Time → Prop) (a b : Time) :=
  (P a ∧ b = endpoint a) ∨ W a b

def loop (P : Time → Prop) (W : Time → Time → Prop) :=
  ∃ s, P s ∧ Relation.ReflTransGen (arc P W) (endpoint s) s

theorem reverse (F : World) (a b : Time) :
    bound F b a ↔ record a b original ≤ record a b F := by
  have u : record a b F + record b a F = 0 := by
    rw [join];simp [record,turn]
  have v : record a b original + record b a original = 0 := by
    rw [join];simp [record,turn]
  unfold bound
  constructor <;> intro <;> linarith

theorem pressure_arc (F : World) (s : Time)
    (paid : reading s F ≤ reading s original) : bound F s (endpoint s) :=
  (abs_le.mp (bounded s.property F paid)).2

theorem along {P : Time → Prop} {W : Time → Time → Prop} {F : World}
    (press : ∀ s, P s → reading s F ≤ reading s original)
    (turns : ∀ a b, W a b → bound F a b) {a b : Time}
    (walk : Relation.ReflTransGen (arc P W) a b) : bound F a b := by
  induction walk with
  | refl => simp [bound,record,turn]
  | @tail b c _ edge ih =>
    have h : bound F b c := by
      rcases edge with ⟨p,rfl⟩|q
      · exact pressure_arc F b (press b p)
      · exact turns b c q
    unfold bound at *
    rw [← join F a b c,← join original a b c]
    exact add_le_add ih h

def recovered (F : World) := ∀ t q : ℝ, 0 ≤ t → 0 < q → F.val t q = classic t q

theorem close (F : World) (s : Time)
    (pr : reading s F ≤ reading s original) (back : bound F (endpoint s) s) :
    recovered F := by
  have e := le_antisymm (pressure_arc F s pr) ((reverse F s (endpoint s)).mp back)
  intro t q ht hq
  simpa using (restore s.property F 1 (by norm_num) pr (by simpa [endpoint] using e)
    ht hq).symm

theorem cycle {P : Time → Prop} {W : Time → Time → Prop} {F : World}
    (press : ∀ s, P s → reading s F ≤ reading s original)
    (turns : ∀ a b, W a b → bound F a b)
    (path : loop P W) : recovered F := by
  obtain ⟨s,h,back⟩ := path
  exact close F s (press s h) (along press turns back)

theorem at_band {F : World} (recov : recovered F) : Located F := by
  have low : D original ≤ π/32000 := by
    simp [D,original,energyAt,Mixture.dot,pairing]
    positivity
  have eq (q : ℝ) (hq : 0 ≤ q) :
      Mixture.speed (F.val 3) q = Mixture.speed (original.val 3) q := by
    rcases hq.eq_or_lt with e|e
    · simp [Mixture.speed,← e]
    · rw [Mixture.speed,recov 3 q (by norm_num) e]
      rfl
  obtain ⟨⟨a,ha,best⟩,inside⟩ := locate original low
  refine ⟨⟨a,ha,?_⟩,?_⟩
  · intro q hq
    rw [eq q hq,eq a ha]
    exact best q hq
  intro q hq maximal
  apply inside q hq
  intro v hv
  rw [← eq v hv,← eq q hq]
  exact maximal v hv

theorem located_cycle {P : Time → Prop} {W : Time → Time → Prop} {F : World}
    (press : ∀ s, P s → reading s F ≤ reading s original)
    (turns : ∀ a b, W a b → bound F a b) (path : loop P W) : Located F :=
  at_band (cycle press turns path)

theorem three (F : World) (p0 : reading 0 F ≤ reading 0 original)
    (p1 : reading 1 F ≤ reading 1 original) (r : record 0 3 original ≤ record 0 3 F) :
    recovered F := by
  let a : Time := ⟨0,by norm_num⟩
  let b : Time := ⟨1,by norm_num⟩
  let c : Time := ⟨3,by norm_num⟩
  have b₁ : endpoint a = b := by ext; norm_num [endpoint,a,b,Axis.matchTime]
  have c₁ : endpoint b = c := by ext; norm_num [endpoint,b,c,Axis.matchTime]
  have u := pressure_arc F b p1
  rw [c₁] at u
  apply close F a p0
  rw [b₁,reverse]
  have e : record a c original ≤ record a c F := r
  rw [← join original a b c,← join F a b c] at e
  unfold bound at u
  linarith only [u,e]

/-- The nonzero allowances of the same loop control a sum of two
squared norms. A zero allowance forces both to vanish. -/
theorem three_budget {F : World} {u v w : ℝ}
    (p0 : reading 0 F ≤ reading 0 original + u)
    (p1 : reading 1 F ≤ reading 1 original + v)
    (r : record 0 3 original ≤ record 0 3 F + w) :
    2*well (classic+(-1:ℝ) • F.val) 0 + 8*well (classic+(-1:ℝ) • F.val) 1
      ≤ 2*u + 8*v + w := by
  have split (Y : World) : record 0 1 Y + record 1 3 Y = record 0 3 Y :=
    join Y ⟨0,by norm_num⟩ ⟨1,by norm_num⟩ ⟨3,by norm_num⟩
  have h0 := receipt (by norm_num : (0:ℝ)≤0) F (-1)
  have h1 := receipt (by norm_num : (0:ℝ)≤1) F (-1)
  have e0 := normalized (by norm_num : (0:ℝ)≤0)
  have e1 := normalized (by norm_num : (0:ℝ)≤1)
  norm_num [Axis.matchTime,widthAt] at h0 h1 e0 e1 ⊢
  linarith only [h0,h1,e0,e1,p0,p1,r,split original,split F]

#print axioms reverse
#print axioms pressure_arc
#print axioms along
#print axioms close
#print axioms cycle
#print axioms at_band
#print axioms located_cycle
#print axioms three
#print axioms three_budget
end RingLab.Withdraw
