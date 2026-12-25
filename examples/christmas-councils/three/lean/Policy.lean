import Triangle

/- When can the public rule for a legal draw be enforced by pair checks? -/
namespace Policy
open Triangle

def zeroBit : Bit := false
def someRel (D : Type) (f : Rel D → Prop) : Prop := ∃ r, f r
def everyPolicy (D : Type) (f : (D → D → D → Prop) → Prop) : Prop := ∀ r, f r

def DefinedByPairs : (D : Type) → (D → D → D → Prop) → Prop :=
fun D legal =>
  someRel D (fun p => someRel D (fun q => someRel D (fun r =>
    everyD D (fun a => everyD D (fun b => everyD D (fun c =>
      iffP (legal a b c) (both (p a b) (both (q b c) (r c a)))))))))

def Mix : (D : Type) → (D → D → D → Prop) → Prop :=
fun D legal =>
  everyD D (fun a => everyD D (fun b => everyD D (fun c =>
    everyD D (fun x => everyD D (fun y => everyD D (fun z =>
      implies (legal a b z) (implies (legal x b c)
        (implies (legal a y c) (legal a b c)))))))))

def PolicyLaw : Prop :=
everyType (fun D => everyPolicy D (fun legal =>
  iffP (DefinedByPairs D legal) (Mix D legal)))

def EvenPolicy : Bit → Bit → Bit → Prop :=
fun a b c => eqD Bit (addBit a b) c

def HiddenLaw : Prop :=
both (EvenPolicy zeroBit zeroBit zeroBit)
  (both (EvenPolicy oneBit zeroBit oneBit)
  (both (EvenPolicy zeroBit oneBit oneBit)
  (both (denied (EvenPolicy zeroBit zeroBit oneBit))
        (denied (DefinedByPairs Bit EvenPolicy)))))

theorem policy_law : PolicyLaw := by
  intro D legal
  constructor
  · rintro ⟨p,q,r,h⟩ a b c x y z ab bc ca
    exact (h a b c).mpr ⟨((h a b z).mp ab).1, ((h x b c).mp bc).2.1,
      ((h a y c).mp ca).2.2⟩
  · intro mix
    refine ⟨fun a b => ∃ z, legal a b z, fun b c => ∃ x, legal x b c,
      fun c a => ∃ y, legal a y c, ?_⟩
    intro a b c
    constructor
    · intro h
      exact ⟨⟨c,h⟩, ⟨a,h⟩, ⟨b,h⟩⟩
    · rintro ⟨⟨z,ab⟩,⟨x,bc⟩,⟨y,ca⟩⟩
      exact mix a b c x y z ab bc ca

/-- 001 is rejected, although 000, 101, 011 witness its three pairs. -/
theorem hidden_law : HiddenLaw := by
  have no : ¬ EvenPolicy zeroBit zeroBit oneBit := fun h => Bool.noConfusion h
  refine ⟨rfl,rfl,rfl,no,?_⟩
  intro h
  have m := (policy_law Bit EvenPolicy).mp h
  exact no (m zeroBit zeroBit oneBit oneBit oneBit zeroBit rfl rfl rfl)

end Policy
