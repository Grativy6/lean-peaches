import TreeData

namespace Stripes.Bundle

/-- Both product evaluations and the current binomial coefficient. -/
def read (k z : ℕ) : ℕ → ℤ × ℤ × ℕ
 | 0 => (1,z,1)
 | i+1 =>
    let (p,b,x) := read k z i
    let next := x*(k-i)/(i+1)
    let f := (z:ℤ)-(i+1)
    (f*p+(-2)^(i+1)*next*b,f*b,next)

def lane (k d c v : ℕ) := c*(k.log2+d+6)+v+6

def digits (B M : ℕ) (remaining : ℕ) (z : ℤ) : Bool :=
  match remaining with
  | 0 => true
  | n+1 => z % (M:ℤ) == 0 && digits B M n ((z+(B/2:ℕ))/(B:ℤ))

/-- Read the signed coefficients of the difference from the proposed
    reduction. The size guard makes every centered digit unambiguous. -/
def check (k a d c v code H x : ℕ) : Bool :=
  let q := lane k d c v
  let B := 2^q
  let test := read k (a+2^d*B) c
  let M := 2^(v+1)
  let target := (if code=1 then 0 else 1)+(if code=0 then 0 else (B:ℤ))
  decide (0 < d ∧ d ≤ v ∧ d ≤ H ∧ k<2^H ∧ c ≤ k ∧ a < 2^d ∧ c < a+2^d ∧ v<q ∧ q>1) &&
    decide (2*(c+1)*(2*(k+1)*(a+c+2^d+1))^c+2^(v+1) < B) &&
    decide ((2:ℤ)^(v+H+(if code=0 then 0 else H-d)+(if a≤c then q else 0)) ∣ 2^c*test.2.1) &&
    digits B M (v/d+1) (test.1-2^v*target) &&
    (code==0 || (decide (x<2^H ∧ x%2^d=a ∧ (x≤c ∨ k<x)) &&
       decide ((2:ℤ)^(v+(H-d)) ∣ (read k x c).1)))

/-- At the actual final cutoff no estimate for later indices is
    needed. A region with at most one tag may be left unclaimed. -/
def leaf (k a d c v code H x : ℕ) :=
  if c=k then decide (k<a+2^d) &&
    (code==0 || (decide (0<d ∧ d≤v) && Tree.checkJet k a d c v code))
  else check k a d c v code H x

def valid (k a d : ℕ) : Tree.Cover → Bool
  | .leaf c v code H x => leaf k a d c v code H x
  | .fork p q => valid k a (d+1) p && valid k (a+2^d) (d+1) q

/-- Little-endian preorder. A fork uses one bit. A leaf starts with
    a one followed by fields of 6, 6, 2, 5 and 24 bits. -/
def decode : ℕ → ℕ → Tree.Cover × ℕ
  | 0, _ => (.leaf 0 0 0 0 0, 1)
  | r+1, z =>
    if z%2=0 then
      let (p,s) := decode r (z/2)
      let (q,t) := decode r s
      (.fork p q,t)
    else
      (.leaf (z/2%64) (z/128%64) (z/8192%4) (z/32768%32) (z/1048576%16777216), z/17592186044416)

/-- The two original stripes with the nine exceptions. -/
def forecast (b : ℕ) : Bool := decide (
  ((b%32=14 ∨ b%32=27) ∧ (if b=59 ∨ b=590 ∨ b=955 ∨ b=1083 ∨ b=1979 then 0 else 2)=2)
    ∨ b=29 ∨ b=1012 ∨ b=1053 ∨ b=2036)

/-- Outside the census the separate 44-row test asks for full counts. -/
def charge (k : ℕ) : ℕ := if k≤2048 ∧ forecast k then 2 else 0

def receipt (k z : ℕ) : Bool :=
  let (t,tail) := decode 17 z
  let result := Tree.tally 0 0 t
  tail==0 && valid k 0 0 t && decide (result.2=result.1+1+charge k)

def checkRows (a b : ℕ) : List ℕ → Bool
  | [] => a==b
  | z :: zs => receipt a z && checkRows (a+1) b zs

def Covers (a b : ℕ) := ∀ k, a ≤ k → k < b → ∃ z, receipt k z = true

theorem checked {a b : ℕ} {rows : List ℕ} (ok : checkRows a b rows = true) :
    Covers a b := by
  intro k lo hi
  induction rows generalizing a with
  | nil => simp [checkRows] at ok;omega
  | cons z zs ih =>
    rw [checkRows,Bool.and_eq_true] at ok
    rcases lo.eq_or_lt with rfl|lt
    · exact ⟨z,ok.1⟩
    exact ih ok.2 (by omega)

theorem join {a b c : ℕ} (l : Covers a b) (r : Covers b c) : Covers a c := by
  intro k lo hi
  rcases lt_or_ge k b with early|late
  · exact l k lo early
  exact r k late hi

end Stripes.Bundle
