import Run7to11
import Run8to11
import Run9to11
import Run10to11

namespace LastDigit
open Lean.Grind Std Guard Sweep BandCases
attribute [local instance] Lean.Grind.Ring.intCast
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

def invertB (t : Bool) := !t

def middle1 (f u : Deck) :=
  bitI (zy (pick1 f)) (zy (pick1 u))

def middle2 (f u : Deck) :=
  bitI (zy (pick2 f)) (zy (pick2 u))

def middle3 (f u : Deck) :=
  bitI (zy (pick3 f)) (zy (pick3 u))

def kept (f u : Deck) :=
  middle1 f u + middle2 f u + middle3 f u

def floorOK (f : Deck) (higher : Zed) (u : Deck) :=
  orElseB (equalZ (kept f u) 3) (joinB (equalZ (kept f u) 2) (atleastZ higher (cost f u)))

def budgetB (f : Deck) (higher : Zed) (u : Deck) :=
  orElseB (invertB (negativeLead u)) (floorOK f higher u)

def payB (f : Deck) (higher : Zed) (u : Deck) :=
  joinB (negativeLead u) (equalZ (cost f u) higher)

def choice1 (f : Deck) (higher : Zed) (u : Deck) :=
  joinB (payB f higher u) (equalZ (middle1 f u) 0)

def choice2 (f : Deck) (higher : Zed) (u : Deck) :=
  joinB (payB f higher u) (equalZ (middle2 f u) 0)

def choice3 (f : Deck) (higher : Zed) (u : Deck) :=
  joinB (payB f higher u) (equalZ (middle3 f u) 0)

def threeB (f : Deck) (higher : Zed) (l : Book) :=
  joinB (allCards (budgetB f higher) l)
  (joinB (anyCards (choice1 f higher) l) (joinB (anyCards (choice2 f higher) l) (anyCards (choice3 f higher) l)))

def MiddleLaw (K : Type) [CommRing K] [LE K] [LT K] (f : Deck) (h : Zed) (l : Book) :=
  (∀ u, u∈l → Wins K f u → (kept f u = 3 ∨ (kept f u = 2 ∧ h ≤ cost f u))) ∧
  (∃ u, u∈l ∧ Wins K f u ∧ cost f u=h ∧ middle1 f u=0) ∧
  (∃ u, u∈l ∧ Wins K f u ∧ cost f u=h ∧ middle2 f u=0) ∧
  (∃ u, u∈l ∧ Wins K f u ∧ cost f u=h ∧ middle3 f u=0)

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem middle_law {f : Deck} {h : Zed} {l : Book}
    (oracle : ∀ {u}, u∈l → (Wins K f u ↔ negativeLead u=true)) (g : threeB f h l=true) :
    MiddleLaw K f h l := by
  simp only [threeB,joinB,Bool.and_eq_true,allCards,List.all_eq_true,anyCards,List.any_eq_true,
    choice1,choice2,choice3,payB,equalZ,decide_eq_true_eq] at g
  obtain ⟨b,⟨x0,h0,⟨p0,c0⟩,m0⟩,⟨x1,h1,⟨p1,c1⟩,m1⟩,⟨x2,h2,⟨p2,c2⟩,m2⟩⟩ := g
  refine ⟨?_,⟨x0,h0,(oracle h0).mpr p0,c0,m0⟩,⟨x1,h1,(oracle h1).mpr p1,c1,m1⟩,⟨x2,h2,(oracle h2).mpr p2,c2,m2⟩⟩
  intro u hu hW
  have z := b u hu
  have F := (oracle hu).mp hW
  simpa [budgetB,orElseB,invertB,F,floorOK,equalZ,joinB,atleastZ] using z

theorem keep_7 : threeB r7to11Fine 7 r7to11Book = true := by decide +kernel
theorem price_7 : MiddleLaw K r7to11Fine 7 r7to11Book :=
  middle_law r7to11_choose keep_7

theorem keep_8 : threeB r8to11Fine 7 r8to11Book = true := by decide +kernel
theorem price_8 : MiddleLaw K r8to11Fine 7 r8to11Book :=
  middle_law r8to11_choose keep_8

theorem keep_9 : threeB r9to11Fine 7 r9to11Book = true := by decide +kernel
theorem price_9 : MiddleLaw K r9to11Fine 7 r9to11Book :=
  middle_law r9to11_choose keep_9

theorem keep_10 : threeB r10to11Fine 5 r10to11Book = true := by decide +kernel
theorem price_10 : MiddleLaw K r10to11Fine 5 r10to11Book :=
  middle_law r10to11_choose keep_10

end LastDigit
