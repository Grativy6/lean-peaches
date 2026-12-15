import Plateau

/-! Sharp price for all maximizing radii to lie in the open interval
(1,3), at the specified reference vortex, with angular constant four
after dividing speeds by the nominal speed at radius two. -/
noncomputable section
namespace RingLab.Probe.Band

variable {I J K : Type} {A : Array I} {B : Array J} {C : Array K}

def Reads (A : Array I) (B : Array J) (C : Array K) (f : Profile) :=
  Compatible A 1 (f 2) ∧ Compatible B (1-tightGap) (f 3) ∧ Compatible C (1-wideGap) (f 1)

def Certifies (A : Array I) (B : Array J) (C : Array K) :=
  ∀ f, Allowed f → Reads A B C f → Inside f

def FixedReport (A : Array I) (B : Array J) (C : Array K) (f : Profile) :=
  (∀ i, |(1-A.a i/2)-f 2 (A.p i)| ≤ A.a i/2) ∧
  (∀ j, |(1-tightGap+B.a j/2)-f 3 (B.p j)| ≤ B.a j/2) ∧
  (∀ k, |(1-wideGap+C.a k/2)-f 1 (C.p k)| ≤ C.a k/2)

theorem flat (arr : Array I) (u : ℝ) :
    Compatible arr u (fun _ ↦ u) ∧ ∀ i, |u+arr.a i/2-u| ≤ arr.a i/2 :=
  ⟨⟨fun _ _ ↦ le_add_of_nonneg_right (by positivity),
    fun i ↦ by simpa using (arr.pos i).le⟩,fun i ↦ by
      have h := arr.pos i;rw [abs_le];constructor <;> linarith⟩

theorem witness [Fintype I] (bad : ¬(Covers A B tightGap ∧ Covers A C wideGap)) :
    ∃ f, Allowed f ∧ Reads A B C f ∧ FixedReport A B C f ∧ ¬Inside f := by
  obtain ⟨g1,g2,g3,g4⟩ := certified_gaps
  unfold ceilingB at g2
  unfold ceilingC at g4
  by_cases first : Covers A B tightGap
  · obtain ⟨a,c,z,ha,hc,tie,lower,ra,rc⟩ :=
      collision (by linarith : 0<wideGap) (show ¬Covers A C wideGap from fun ok ↦ bad ⟨first,ok⟩) 1
    let b := fun _ : Circle ↦ 1-tightGap
    obtain ⟨hb,rb⟩ := flat B (1-tightGap)
    have left : ∀ y, 0≤c y ∧ c y≤a y := fun y ↦
      ⟨by linarith [(lower y).1],(lower y).2⟩
    have right : ∀ y, 0≤b y ∧ b y≤a y := fun y ↦
      ⟨by unfold b;linarith,(certifies first ha hb y).le⟩
    obtain ⟨p,q,r,_⟩ := samples a b c
    exact ⟨through a b c,fits ha.1 hb.1 hc.1 left right,by
      rw [Reads,p,q,r];exact ⟨ha,hb,hc⟩,by
      rw [FixedReport,p,q,r];exact ⟨ra,rb,rc⟩,excluded left right z (.inr tie)⟩
  obtain ⟨a,b,z,ha,hb,tie,lower,ra,rb⟩ := collision (by linarith : 0<tightGap) first 1
  let c := fun _ : Circle ↦ 1-wideGap
  obtain ⟨hc,rc⟩ := flat C (1-wideGap)
  have right : ∀ y, 0≤b y ∧ b y≤a y := fun y ↦
    ⟨by linarith [(lower y).1],(lower y).2⟩
  have left : ∀ y, 0≤c y ∧ c y≤a y := fun y ↦
    ⟨by unfold c;linarith,by unfold c;linarith [(lower y).1,(lower y).2]⟩
  obtain ⟨p,q,r,_⟩ := samples a b c
  exact ⟨through a b c,fits ha.1 hb.1 hc.1 left right,by
    rw [Reads,p,q,r];exact ⟨ha,hb,hc⟩,by
    rw [FixedReport,p,q,r];exact ⟨ra,rb,rc⟩,excluded left right z (.inl tie)⟩

theorem equivalent [Fintype I] : Certifies A B C ↔ Covers A B tightGap ∧ Covers A C wideGap := by
  constructor
  · intro good
    by_contra bad
    obtain ⟨f,h,report,_,no⟩ := witness bad
    exact no (good f h report)
  rintro ⟨one,two⟩ _ h ⟨a,b,c⟩
  exact bracket_of_wins h (certifies one a b) (certifies two a c)

def Checkable (E : ℝ) :=
  ∃ (l m n : ℕ) (A : Array (Fin l)) (B : Array (Fin m)) (C : Array (Fin n)),
    Certifies A B C ∧ cost A B C ≤ E

theorem reduction (E : ℝ) :
    Checkable E ↔ ∃ a b c, Fits a b c ∧ price a b c ≤ E := by
  rw [←exact_budget]
  unfold Checkable Affordable
  simp only [equivalent,and_assoc]

theorem window : ¬Checkable 62435.202 ∧ Checkable 62435.205 := by
  constructor
  · rintro ⟨_,_,_,_,_,_,cert,paid⟩
    obtain ⟨a,b⟩ := equivalent.mp cert
    exact (lower a b).not_ge paid
  exact (reduction _).mpr ⟨_,_,_,example_cost.1,example_cost.2.le⟩

#print axioms witness
#print axioms equivalent
#print axioms reduction
#print axioms window
end RingLab.Probe.Band
