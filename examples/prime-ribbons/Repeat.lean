import Lens

/-! A repeated prime can make area plus endpoint insufficient at
every angle, even if arbitrary fixed weights are assigned to the primes. -/
noncomputable section
namespace PrimeRibbon

/-- Four edges, closed by the chord to the origin. -/
def area4 (p q r s : Pt) :=
  (det p (p+q) + det (p+q) (p+q+r) + det (p+q+r) (p+q+r+s))/2

theorem palindrome (p q : Pt) : area4 p q q p = 0 := by
  simp [area4,det]
  ring

/-- Two distinct orders of 36. Both area readings use 2233 for the return. -/
def source36 : Bool → List ℕ
  | false => [2,3,3,2]
  | true => [3,2,2,3]

def traceArea (encode : ℕ → Pt) (xs : List ℕ) : Pt × ℝ :=
  xs.foldl (fun x i => (x.1 + encode i, x.2 + det x.1 (x.1 + encode i) / 2)) (0,0)

theorem four_edges (f : ℕ → Pt) (a b c d : ℕ) :
    traceArea f [a,b,c,d] = (f a + f b + f c + f d, area4 (f a) (f b) (f c) (f d)) := by
  simp [traceArea,area4,det]
  ring

def receipt36 (f : ℕ → Pt) (b : Bool) :=
  let x := traceArea f (source36 b)
  (x.1, x.2 - (traceArea f [2,2,3,3]).2)

theorem both36 : (source36 false).prod = 36 ∧ (source36 true).prod = 36 ∧
    source36 false ≠ source36 true := by decide +kernel

theorem alias36 (f : ℕ → Pt) : receipt36 f false = receipt36 f true := by
  simp only [receipt36, source36, four_edges, palindrome, Prod.mk.injEq, and_true]
  abel

open CleanPeaches.CorpusReceipt CleanPeaches.Layer in
theorem lost36 (f : ℕ → Pt) :
    ¬Decodes (receipt36 f) source36 (fun _ => ()) := by
  intro ok
  exact both36.2.2 ((decodes_iff ..).mp ok false true (alias36 f) rfl)

end PrimeRibbon
