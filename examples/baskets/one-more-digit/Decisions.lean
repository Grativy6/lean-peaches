import Agreement

namespace LastDigit
open Lean.Grind Std Guard Sweep BandCases
attribute [local instance] Lean.Grind.Ring.intCast
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

abbrev Deck := XY Zed × XY Zed × XY Zed × XY Zed × XY Zed
abbrev Book := List Deck
def deck (a b c d e : XY Zed) : Deck := (a,b,c,d,e)
def pick0 (a : Deck) := a.1
def pick1 (a : Deck) := a.2.1
def pick2 (a : Deck) := a.2.2.1
def pick3 (a : Deck) := a.2.2.2.1
def pick4 (a : Deck) := a.2.2.2.2
def equalZ (a b : Zed) := decide (a=b)
def belowZ (a b : Zed) := decide (a<b)
def atleastZ (a b : Zed) := decide (a≤b)
def joinB (a b : Bool) := a && b
def orElseB (a b : Bool) := a || b
def bitI (n m : Zed) : Zed := if n=m then 1 else 0
def quads (ls : List (XY Zed)) (f : XY Zed → Book) := ls.flatMap f
def keepTwo (k n u sense : Zed) : List Zed :=
  if n-k*u=k*sense then [n+sense,n] else [n+sense]
def squareChoices (l h : List Zed) :=
  l.flatMap fun a => h.map fun b => pairI a b
def singleCard (g : Deck) : Book := [g]
def allCards (f : Deck → Bool) (l : Book) := l.all f
def anyCards (f : Deck → Bool) (l : Book) := l.any f
def total (f : Deck → Bool) (l : Book) : Nat := (l.filter f).length
def size (l : Book) : Nat := l.length

def plans (k : Zed) (o f : XY Zed) (w : Zed) :=
  squareChoices (keepTwo k (zx f) (zx o) w) (keepTwo k (zy f) (zy o) (0-w))

def book (k : Zed) (o f : Deck) :=
  quads (plans k (pick0 o) (pick0 f) 1) (fun p0 =>
  quads (plans k (pick1 o) (pick1 f) (-1)) (fun p1 =>
  quads (plans k (pick2 o) (pick2 f) 1) (fun p2 =>
  quads (plans k (pick3 o) (pick3 f) (-1)) (fun p3 =>
  quads (plans k (pick4 o) (pick4 f) 1) (fun p4 =>
  singleCard (deck p0 p1 p2 p3 p4))))))

def paid (f u : XY Zed) :=
  bitI (zx f) (zx u) + bitI (zy f) (zy u)

def cost (f u : Deck) :=
  paid (pick0 f) (pick0 u) +
  paid (pick1 f) (pick1 u) +
  paid (pick2 f) (pick2 u) +
  paid (pick3 f) (pick3 u) +
  paid (pick4 f) (pick4 u)

def soundFile (f : Deck) :=
  steady (pick0 f) (pick1 f) (pick2 f) (pick3 f) (pick4 f)

def betweenB (a b : Zed) :=
  joinB (belowZ (a-2) b) (belowZ b (a+2))

def touchB (f u : XY Zed) :=
  joinB (betweenB (zx f) (zx u)) (betweenB (zy f) (zy u))

def withinB (f u : Deck) :=
  joinB (touchB (pick0 f) (pick0 u)) (joinB (touchB (pick1 f) (pick1 u)) (joinB (touchB (pick2 f) (pick2 u)) (joinB (touchB (pick3 f) (pick3 u)) (touchB (pick4 f) (pick4 u)))))

def negativeLead (u : Deck) :=
  belowZ (heightZ (pick0 u) (pick1 u) (pick2 u) (pick3 u) (pick4 u)) 0

def negativeDelta (u : Deck) :=
  belowZ (discZ (pick0 u) (pick1 u) (pick2 u) (pick3 u) (pick4 u)) 0

def lowerOK (f : Deck) (price : Zed) (u : Deck) :=
  joinB (withinB f u) (orElseB (joinB (negativeLead u) (atleastZ price (cost f u))) (negativeDelta u))

def upperOK (f : Deck) (price : Zed) (u : Deck) :=
  joinB (withinB f u) (joinB (negativeLead u) (equalZ (cost f u) price))

def bothOK (f : Deck) (price : Zed) (l : Book) :=
  joinB (allCards (lowerOK f price) l) (anyCards (upperOK f price) l)
def Wins (K : Type) [CommRing K] [LE K] [LT K] (f u : Deck) :=
  Certain K (pick0 f) (pick1 f) (pick2 f) (pick3 f) (pick4 f) (pick0 u) (pick1 u) (pick2 u) (pick3 u) (pick4 u)
def Allows (K : Type) [CommRing K] [LE K] [LT K] (f u : Deck) :=
  Rival K (pick0 f) (pick1 f) (pick2 f) (pick3 f) (pick4 f) (pick0 u) (pick1 u) (pick2 u) (pick3 u) (pick4 u)
theorem inside_law {f u : Deck} (h : withinB f u = true) :
    admissible (pick0 f) (pick1 f) (pick2 f) (pick3 f) (pick4 f) (pick0 u) (pick1 u) (pick2 u) (pick3 u) (pick4 u) := by
  simpa only [withinB,touchB,betweenB,joinB,belowZ,Bool.and_eq_true,decide_eq_true_eq,admissible,visits,dxBand,bothI,sideI] using h

def Answer (K : Type) [CommRing K] [LE K] [LT K] (f : Deck) (p : Zed) (l : Book) :=
    (∀ u, u∈l → (Wins K f u ∧ p ≤ cost f u) ∨ Allows K f u) ∧
     (∃ u, u∈l ∧ Wins K f u ∧ cost f u=p)

def Price (K : Type) [CommRing K] [LE K] [LT K] (f : Deck) (p : Zed) (l : Book) :=
    (∀ u, u∈l → Wins K f u → p ≤ cost f u) ∧
    (∃ u, u∈l ∧ Wins K f u ∧ cost f u=p)

theorem answer_law {f : Deck} {p : Zed} {l : Book} (s : soundFile f)
    (ok : bothOK f p l = true) : Answer K f p l := by
  simp only [bothOK,allCards,anyCards,joinB,Bool.and_eq_true,List.all_eq_true,List.any_eq_true] at ok
  constructor
  · intro u hu
    have t := ok.1 u hu
    simp only [lowerOK,joinB,orElseB,Bool.and_eq_true,Bool.or_eq_true,negativeLead,negativeDelta,
      belowZ,atleastZ,decide_eq_true_eq] at t
    rcases t.2 with g|g
    · exact .inl ⟨certain_law s (inside_law t.1) g.1,g.2⟩
    · exact .inr (rival_law s (inside_law t.1) g)
  · obtain ⟨u,hu,t⟩ := ok.2
    simp only [upperOK,joinB,Bool.and_eq_true,negativeLead,belowZ,equalZ,decide_eq_true_eq] at t
    exact ⟨u,hu,certain_law s (inside_law t.1) t.2.1,t.2.2⟩

omit [OrderedRing K] in
theorem price_law {f : Deck} {p : Zed} {l : Book} (g : Answer K f p l) :
    Price K f p l := by
  refine ⟨?_,g.2⟩
  intro u hu h
  rcases g.1 u hu with t|t
  · exact t.2
  · exact False.elim (conflict_law t h)

omit [OrderedRing K] in
theorem selection_law {f : Deck} {p : Zed} {l : Book} (g : Answer K f p l) {u : Deck}
    (hu : u∈l) : Wins K f u ↔ ¬ Allows K f u := by
  constructor
  · exact fun h t => conflict_law t h
  · intro h
    rcases g.1 u hu with a|a
    · exact a.1
    · exact False.elim (h a)

theorem exact_law {f : Deck} {p : Zed} {l : Book} (s : soundFile f)
    (ok : bothOK f p l = true) {u : Deck} (h : u∈l) :
    Wins K f u ↔ negativeLead u = true := by
  have t := (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp ok).1) u h
  have z := (Bool.and_eq_true _ _ |>.mp t).1
  constructor
  · intro a
    have m := (Bool.and_eq_true _ _ |>.mp t).2
    simp only [orElseB,joinB,Bool.or_eq_true,Bool.and_eq_true,negativeDelta,belowZ,decide_eq_true_eq] at m
    rcases m with b|b
    · exact b.1
    · exact False.elim (conflict_law (rival_law s (inside_law z) b) a)
  · intro b
    exact certain_law s (inside_law z) (of_decide_eq_true b)

end LastDigit
