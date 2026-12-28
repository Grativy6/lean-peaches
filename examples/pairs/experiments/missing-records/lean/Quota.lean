import Openings
namespace Suite
open Tally

def pairIn (i j : Nat) (es : List Edge) := (i,j)∈es ∨ (j,i)∈es
def bothWays (es : List Edge) := es ++ es.map Prod.swap
def allArcs (n : Nat) (es : List Edge) := ∀ i j, i<n → j<n → i≠j → (i,j)∈es
def dest (x : Nat) : List Edge → List Nat
  | [] => []
  | (i,j)::es => if i=x then j::dest x es else dest x es

theorem inBoth (i j : Nat) (es : List Edge) :
    (i,j)∈bothWays es ↔ pairIn i j es := by
  unfold bothWays pairIn
  rw [List.mem_append,List.mem_map]
  constructor
  · rintro (u|⟨⟨a,b⟩,v,e⟩)
    · exact Or.inl u
    · change (b,a)=(i,j) at e
      cases e;exact Or.inr v
  · rintro (u|v)
    · exact Or.inl u
    · exact Or.inr ⟨(j,i),v,rfl⟩

theorem openedFirst (x y i j : Nat) (b : Bool) (l : List Nat) (_ne : i≠j)
    (asked : (i,j)∈taps x y b l) :
    ((i=x ∧ j=y) ∨ (i=y ∧ j=x)) ∨ pairIn i j (opened x y l) := by
  induction l generalizing x y b with
  | nil => simp [taps] at asked
  | cons z l ih =>
    by_cases repeated : z=y
    · simp only [taps,opened,repeated,↓reduceIte] at asked ⊢
      exact ih _ _ _ asked
    · have move : (z=x ∧ b=true ∧ (i,j)=(x,y)) ∨ (i,j)∈taps y z false l := by
        rw [taps] at asked
        simp only [repeated,↓reduceIte] at asked
        split at asked
        · rename_i h
          rcases List.mem_cons.mp asked with eq|late
          · exact Or.inl ⟨h.1,h.2,eq⟩
          · exact Or.inr late
        · exact Or.inr asked
      rcases move with ⟨_,_,e⟩|u
      · cases e;exact Or.inl (Or.inl ⟨rfl,rfl⟩)
      rcases ih _ _ _ u with fresh|before
      · by_cases back : z=x
        · left;omega
        · right
          simp only [opened,pairIn,repeated,back,↓reduceIte,List.mem_cons,Prod.mk.injEq]
          omega
      · right
        rw [opened]
        simp only [repeated,↓reduceIte]
        split
        · exact before
        · rcases before with e|e
          · exact Or.inl (List.mem_cons_of_mem _ e)
          · exact Or.inr (List.mem_cons_of_mem _ e)

theorem allOpen {n : Nat} {S : Plan} (hit : covers n S) : allArcs n (bothWays (bank S)) := by
  intro i j hi hj ne
  obtain ⟨s,v,m⟩ := List.mem_flatMap.mp (hit _ _ hi hj ne)
  rcases openedFirst s.1 s.1 i j false s.2 ne m with e|e
  · omega
  apply (inBoth i j _).mpr
  rcases e with e|e
  · exact Or.inl (List.mem_flatMap.mpr ⟨s,v,e⟩)
  · exact Or.inr (List.mem_flatMap.mpr ⟨s,v,e⟩)

theorem dest_mem (i j : Nat) (es : List Edge) (found : (i,j)∈es) : j∈dest i es := by
  induction es with
  | nil => contradiction
  | cons e es ih =>
    rcases e with ⟨x,y⟩
    rcases List.mem_cons.mp found with a|v
    · cases a;simp [dest]
    · rw [dest];split
      · exact List.mem_cons_of_mem _ (ih v)
      · exact ih v

theorem countD (n : Nat) (es : List Edge) : sum n (fun i => (dest i es).length)≤es.length := by
  induction es with
  | nil => simp [dest,constant]
  | cons e es ih =>
    rcases e with ⟨x,y⟩
    have step : ∀ i, i<n → (dest i ((x,y)::es)).length=(dest i es).length+one x i := by
      intro i _
      unfold one;rw [dest]
      split <;> simp
    have bound : sum n (one x) ≤ 1 := by
      by_cases valid : x<n
      · rw [unit _ valid];omega
      · have zero : ∀ i, i<n → one x i=0 := by intro i hi;unfold one;split <;> omega
        rw [same zero,constant];omega
    rw [same step,add,List.length_cons]
    omega

theorem count {n : Nat} {es : List Edge} (cover : allArcs n es) :
    n*(n-1) ≤ es.length := by
  have row : ∀ i, i<n → n-1 ≤ (dest i es).length := by
    intro i hi
    have sub : List.range n ⊆ i::dest i es := by
      intro j mem
      have hj := List.mem_range.mp mem
      by_cases eq : i=j
      · simp [eq]
      · exact List.mem_cons_of_mem _ (dest_mem _ _ _ (cover _ _ hi hj eq))
    have lim := List.nodup_range.length_le_of_subset sub
    simp only [List.length_range,List.length_cons] at lim;omega
  have bound := Nat.le_trans (mono row) (countD n es)
  rw [constant,Nat.mul_comm] at bound
  exact bound

def needed (n : Nat) := (n+1)/2
def bill (n : Nat) := (5*(n*(n-1))+1)/2+needed n
theorem lower {n : Nat} {S : Plan} (size : 2≤n) (ok : permitted n S) (hit : covers n S) :
    needed n≤S.length ∧ 5*(n*(n-1))+2*S.length ≤ 2*total S ∧ bill n≤total S := by
  have first := count (allOpen hit)
  rw [bothWays,List.length_append,List.length_map] at first
  have price := invoice S
  have all := count (n:=n) (es:=allTests S) hit
  have per := distinctCost ok
  have len : n≤2*S.length := by
    by_cases short : 2*S.length<n
    · have := Nat.mul_lt_mul_of_pos_right short (show 0<n-1 by omega)
      rw [Nat.mul_assoc] at this;omega
    · omega
  unfold bill needed
  omega
end Suite
