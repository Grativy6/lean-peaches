import TheSameDraw

namespace DrawBoundary

def eqN (a b : Nat) := a = b
def ltN (a b : Nat) := a < b
def leN (a b : Nat) := a ≤ b
def eqB (a b : Bool) := a = b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def negP (a : Prop) := ¬a
def allP (f : Prop → Prop) := ∀ p, f p
def allN (f : Nat → Prop) := ∀ i, f i
def allSet (f : (Nat → Prop) → Prop) := ∀ s, f s
def allMask (f : (Nat → Bool) → Prop) := ∀ s, f s
def beforeN (a : Nat) := a-1
def zero := 0
def yesB := true
def chooseA (p d : Nat) := TheSameDraw.pick p d

def Match : Nat → Nat → Nat → (Nat → Prop) → Prop :=
fun n p q s =>
  allN (fun d => implies (ltN d n) (implies (s d) (eqB (chooseA p d) (chooseA q d))))

def Checks : Nat → Nat → (Nat → Prop) → Prop :=
fun n p s =>
  allN (fun q => implies (leN q n) (implies (Match n p q s) (eqN q p)))

def Edges : Nat → Nat → (Nat → Prop) → Prop :=
fun n p s =>
  both (implies (ltN zero p) (s (beforeN p))) (implies (ltN p n) (s p))

def Stable : (Nat → Prop) → Prop :=
fun s => allN (fun d => implies (negP (negP (s d))) (s d))

def StrictLaw : Prop :=
allN (fun p => allN (fun d => iffP (eqB (chooseA p d) yesB) (ltN d p)))

def WeakLaw : Prop :=
allN (fun n => allN (fun p => allSet (fun s =>
  implies (leN p n) (iffP (Checks n p s) (Edges n p (fun d => negP (negP (s d))))))))

def StableLaw : Prop :=
allN (fun n => allN (fun p => allSet (fun s =>
  implies (Stable s) (implies (leN p n) (iffP (Checks n p s) (Edges n p s))))))

def MaskLaw : Prop :=
allN (fun n => allN (fun p => allMask (fun s =>
  implies (leN p n) (iffP (Checks n p (fun i => eqB (s i) yesB))
                          (Edges n p (fun i => eqB (s i) yesB))))))

def BoundaryLaw : Prop :=
allN (fun n => allN (fun p => allSet (fun s =>
  implies (leN p n) (iffP (Checks n p s) (Edges n p s)))))

def DneLaw : Prop :=
iffP BoundaryLaw (allP (fun a => implies (negP (negP a)) a))

def UniversalLaw : Prop :=
allN (fun n => allSet (fun s =>
  iffP (allN (fun p => implies (leN p n) (Checks n p s)))
       (allN (fun d => implies (ltN d n) (s d)))))

def SixtyLaw : Prop :=
allSet (fun s => iffP (Checks 100 60 s) (both (s 59) (s 60)))

theorem strict_law : StrictLaw := by
  intro p d
  simp [chooseA,TheSameDraw.pick,eqB,yesB,ltN,iffP]

theorem boundary_law : BoundaryLaw := by
  intro n p s valid
  exact TheSameDraw.boundary_iff valid s

theorem stable_law : StableLaw := by
  intro n p s _ valid
  exact boundary_law n p s valid

theorem weak_law : WeakLaw := by
  intro n p s valid
  have h := boundary_law n p s valid
  unfold iffP at h ⊢
  rw [h]
  constructor
  · rintro ⟨l,r⟩
    exact ⟨fun t z => z (l t),fun t z => z (r t)⟩
  rintro ⟨l,r⟩
  exact ⟨fun t => Classical.byContradiction (l t),fun t => Classical.byContradiction (r t)⟩

theorem mask_law : MaskLaw := by
  intro n p s valid
  exact boundary_law n p (fun i => eqB (s i) yesB) valid

theorem dne_law : DneLaw := by
  constructor
  · intro b a h
    have test : Checks 1 0 (fun _ => a) :=
      (weak_law 1 0 (fun _ => a) (by unfold leN; decide)).mpr ⟨fun e => (Nat.lt_irrefl 0 e).elim, fun _ => h⟩
    exact ((b 1 0 (fun _ => a) (by unfold leN; decide)).mp test).2 (by unfold ltN; decide)
  · intro _
    exact boundary_law

theorem universal_law : UniversalLaw := by
  intro n s
  exact TheSameDraw.universal_iff n s

theorem sixty_law : SixtyLaw := by
  intro s
  exact TheSameDraw.sixty s

end DrawBoundary
