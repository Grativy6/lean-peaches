import Transport
import CleanPeaches.Translation.Permits

/-! The reader asks for the order on the six possible listings
of factors of 30. Its observation contains both endpoint and
signed area. All weights and both frames are supplied. -/
noncomputable section
namespace PrimeRibbon
open Route CleanPeaches.CorpusReceipt CleanPeaches.Layer

def read (x : Steps) (r : Route) := (endpoint (order x r), discrepancy x r)
def blank (_ : Route) := ()
def asks (r : Route) := before23 r=true

theorem fiber (f g : Frame) (x : Steps) (r s : Route) :
    read (change f g x) r=read (change f g x) s ↔ discrepancy x r=discrepancy x s := by
  simp only [read,same_finish,Prod.mk.injEq,true_and,same_readings]

theorem open_unit (f g : Frame) :
    OpenAt (read (change f g (unit golden))) blank asks r253 := by
  have eq := (fiber f g _ r325 r253).mpr (collision golden).1.symm
  exact ⟨fun ok => Bool.false_ne_true (ok r325 eq rfl),fun no => no r253 rfl rfl rfl⟩

theorem no_derived_repair {A : Type*} (f g : Frame) (post : Pt × ℝ → A) :
    let obs := read (change f g (unit golden))
    ¬Decodes obs id (post ∘ obs) := by
  intro obs yes
  have eq := (fiber f g _ r253 r325).mpr (collision golden).1
  have same := (decodes_iff ..).mp yes r253 r325 eq (congrArg post eq)
  cases same

theorem with_bit (f g : Frame) :
    Decodes (read (change f g (unit golden))) id before23 := by
  apply (decodes_iff ..).mpr
  intro r s eq bit
  exact one_bit inside (Prod.ext ((fiber f g _ r s).mp eq) bit)

theorem weighted (f g : Frame) :
    Decodes (read (change f g (vogel golden))) id blank := by
  apply (decodes_iff ..).mpr
  intro r s eq _
  exact six inside ((fiber f g _ r s).mp eq)

theorem weighted_needs_history (f g : Frame) :
    ¬∃ post : Pt × ℝ → Pt × ℝ, ∀ r,
      post (read (change f g (unit golden)) r)=read (change f g (vogel golden)) r := by
  rintro ⟨post,eq⟩
  have c := congrArg post ((fiber f g _ r253 r325).mpr (collision golden).1)
  rw [eq,eq] at c
  cases (decodes_iff ..).mp (weighted f g) r253 r325 c rfl

#print axioms PrimeRibbon.open_unit
#print axioms PrimeRibbon.no_derived_repair
#print axioms PrimeRibbon.with_bit
#print axioms PrimeRibbon.weighted
#print axioms PrimeRibbon.weighted_needs_history
end PrimeRibbon
