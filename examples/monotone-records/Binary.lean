import Mirror

/- A concrete writer. Stop at the end of the first available run,
   or at the step limit if it arrives first. -/
namespace Binary
open Stride Mirror

def slide (L : List Bool) (a : Bool) (i : Nat) : Nat → Nat
  | 0 => i
  | k+1 => if L[i+1]? = some a then slide L a (i+1) k else i

theorem range {L : List Bool} {a i} (h : L[i]? = some a) (k : Nat) :
    let j := slide L a i k
    i ≤ j ∧ j ≤ i+k ∧ (∀ z, i ≤ z → z ≤ j → L[z]? = some a) ∧
    (j = i+k ∨ L[j+1]? ≠ some a) := by
  induction k generalizing i with
  | zero =>
    simp only [slide,Nat.add_zero,Nat.le_refl,true_and,true_or,and_true]
    intro z p q
    rwa [show z=i by omega]
  | succ k ih =>
    rw [slide]
    split
    · rename_i m
      obtain ⟨l,u,r,f⟩ := ih m
      refine ⟨by omega,by omega,?_,?_⟩
      · intro z p q
        by_cases eq : z=i
        · rwa [eq]
        exact r z (by omega) q
      · rw [show i+(k+1)=i+1+k by omega]
        exact f
    · rename_i m
      refine ⟨by omega,by omega,?_,Or.inr m⟩
      intro z p q
      rwa [show z=i by omega]

def select (L : List Bool) (lo hi : Nat) (a : Bool) :=
  let q := Writer.seek L lo a
  slide L a q (hi-q)

def write (L : List Bool) (J : Nat) : Rule Bool :=
  fun _ i a => select L i (i+J) a

/-- We may restrict the offered interval to a suffix starting at b.
    This lets a single initial instruction exclude level zero. -/
theorem from_floor {L : List Bool} {J i a j b} (size : L.length ≤ b+2*J+4)
    (start : i ≤ b) (lb : b ≤ j) (r : move L false J i a j) :
    b ≤ select L b (i+J) a ∧ move L false J i a (select L b (i+J) a) ∧
    covers L J (select L b (i+J) a) j := by
  let q := Writer.seek L b a
  let x := slide L a q (i+J-q)
  obtain ⟨l,u,h,_⟩ := r
  obtain ⟨base,le,hit⟩ := Writer.minimal lb h
  change b ≤ q at base
  change q ≤ j at le
  change L[q]? = some a at hit
  obtain ⟨lo,hi,run,stop⟩ := range hit (i+J-q)
  change q ≤ x at lo
  change x ≤ q+(i+J-q) at hi
  change (∀ z, q ≤ z → z ≤ x → L[z]? = some a) at run
  change x=q+(i+J-q) ∨ L[x+1]? ≠ some a at stop
  refine ⟨Nat.le_trans base lo,⟨by change i ≤ x;omega,by change x ≤ i+J;omega,run x lo (Nat.le_refl _),by simp⟩,?_⟩
  by_cases first : j ≤ x
  · exact block first (fun z p e => run z (by omega) e)
  have ne : L[x+1]? ≠ some a := stop.resolve_left (by omega)
  obtain ⟨jn,_⟩ := List.getElem?_eq_some_iff.mp h
  have sn : x+1 < L.length := by omega
  have e := List.getElem?_eq_getElem sn
  have opposite : L[x+1] ≠ a := fun eq => ne (by rwa [eq] at e)
  rw [Bool.eq_not_of_ne opposite] at e
  have c : covers L J q j :=
    two_changes (t:=x+1) (u:=j) (by omega) hit
      ⟨by omega,by omega,e,by simp⟩ ⟨by omega,by omega,h,by simp⟩ (Nat.le_refl _) h
  exact fun xs w => block lo run _ (c xs w)

theorem wins {L : List Bool} {J i a j} (size : L.length ≤ 2*J+4)
    (r : move L false J i a j) (prior : List Bool) :
    move L false J i a (write L J prior i a) ∧
    covers L J (write L J prior i a) j :=
  (from_floor (by omega) (Nat.le_refl i) r.1 r).2

theorem online {L : List Bool} {J} (size : L.length ≤ 2*J+4) :
    universal L false J (write L J) := by
  intro prior i xs
  induction xs generalizing prior i with
  | nil => exact fun _ => True.intro
  | cons b xs ih =>
    rintro ⟨k,m,p⟩
    obtain ⟨v,c⟩ := wins size m prior
    exact ⟨v,ih _ _ (c xs p)⟩

end Binary
