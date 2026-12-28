import Children
import Rivals

namespace DigitSight
open Branch19 Window.PrimeBand
open Window.Nineteen (west east)

abbrev Panel := Nat → Bool
def slot (p i n : Nat) := n%p^(i+1)/p^i
def equal (h : Panel) (p l x y : Nat) :=
  ∀ i,i<l → h i=true → slot p i x=slot p i y
def separates (h : Panel) (d : Nat) :=
  ∃ i,i<d+2 ∧ h i=true ∧ slot 19 i (west.row d)≠slot 19 i (east.row d)
def decides (h : Panel) (d : Nat) := ∀ x y,valid (d+1) x → valid (d+1) y →
  equal h 19 (d+3) x y → (nextOK (d+1) x ↔ nextOK (d+1) y)
def enough (h : Panel) (d : Nat) := h (d+2)=true ∧
  (newest d (west.row (d+1))=newest d (east.row (d+1)) ∨ separates h d)
def works (h : Panel) :=
  ∀ x y,record 2 x → record 2 y → equal h 17 3 x y → (record 3 x ↔ record 3 y)
def checks (h : Panel) := h 2=true ∧ (h 0=true ∨ h 1=true)

variable {d i : Nat} {h : Panel}

theorem preserved (x a : Nat) (I : i<d+2) :
    slot 19 i (child d x a)=slot 19 i x := by
  have D : 19^(i+1) ∣ a*width d := dvd_mul_of_dvd_right
    (pow_dvd_pow 19 (by omega : i+1≤d+2)) _
  unfold slot child
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd D,Nat.add_zero,Nat.mod_mod]

theorem high {a b : Nat} (A : a<width d) (B : b<19) :
    slot 19 (d+2) (child d a b)=b := by
  obtain ⟨K,_,R⟩ := join A B
  unfold slot
  unfold width at K
  rw [show d+2+1=d+1+2 by omega,Nat.mod_eq_of_lt K]
  exact R

theorem watches {x y i j : Nat} (X : x<width d) (Y : y<width d) (I : i<19) (J : j<19) :
    equal h 19 (d+3) (child d x i) (child d y j) ↔
    equal h 19 (d+2) x y ∧ (h (d+2)=true → i=j) := by
  constructor
  · intro G
    constructor
    · intro z Z U
      have T := G z (by omega) U
      rwa [preserved _ _ Z,preserved _ _ Z] at T
    · intro H
      have T := G (d+2) (by omega) H
      rwa [high X I,high Y J] at T
  · rintro ⟨A,B⟩ t T H
    by_cases E : t=d+2
    · subst t;rw [high X I,high Y J];exact B H
    rw [preserved _ _ (by omega),preserved _ _ (by omega)]
    exact A t (by omega) H

theorem line (P : decides h d) : enough h d := by
  have H (x y i j : Nat) (X : several d x) (Y : several d y) (I : i<19) (J : j<19)
      (A : equal h 19 (d+2) x y) (B : h (d+2)=true → i=j) :
      nextOK (d+1) (child d x i) ↔ nextOK (d+1) (child d y j) :=
    P _ _ ((choices _ _).mpr ⟨_,_,X,I,rfl⟩) ((choices _ _).mpr ⟨_,_,Y,J,rfl⟩)
      ((watches (inside X).1 (inside Y).1 I J).mpr ⟨A,B⟩)
  let a := newest d (west.row (d+1))
  let b := newest d (east.row (d+1))
  have I := (chosen west.notebook d).1
  constructor
  · by_contra U
    let j := if a=0 then 1 else 0
    have J : j<19 := by unfold j;split <;> decide
    have T := H _ _ _ _ (.inl rfl) (.inl rfl) I J
      (fun _ _ _ => rfl) (fun e => (U e).elim)
    rw [correct west.notebook d I,correct west.notebook d J] at T
    have E : j=a := T.mp rfl
    unfold j at E;split at E <;> omega
  · by_cases E : a=b
    · exact .inl E
    right
    by_contra Z
    have A : equal h 19 (d+2) (west.row d) (east.row d) := by
      intro t T K
      by_contra N
      exact Z ⟨t,T,K,N⟩
    have U := H _ _ _ _ (.inl rfl) (.inr rfl) I I A (fun _ => rfl)
    rw [correct west.notebook d I,correct east.notebook d I] at U
    exact E (U.mp rfl)

theorem panel (h : Panel) (d : Nat) : decides h d ↔ enough h d := by
  refine ⟨line,?_⟩
  rintro ⟨H,C⟩ x y X Y R
  obtain ⟨u,i,U,I,rfl⟩ := (choices d x).mp X
  obtain ⟨v,j,V,J,rfl⟩ := (choices d y).mp Y
  obtain ⟨B,E⟩ := (watches (inside U).1 (inside V).1 I J).mp R
  specialize E H
  subst j
  rcases C with D|⟨k,K,A,N⟩
  · rcases U with rfl|rfl <;> rcases V with rfl|rfl <;>
      simp only [correct west.notebook d I,correct east.notebook d I,D]
  · have Z := B k K A
    rcases U with rfl|rfl <;> rcases V with rfl|rfl
    · rfl
    · exact (N Z).elim
    · exact (N Z.symm).elim
    · rfl

theorem latest (n : Nat) : slot 17 2 n=Rivals.child n := by
  change n%4913/289=n/289%17
  omega

theorem middle (n : Nat) (R : record 2 n) : slot 17 1 n=2 ↔ Rivals.nine n := by
  rw [stage2] at R
  change n%289/17=2 ↔ n%17=9
  omega

theorem panel17 (h : Panel) : works h ↔ checks h := by
  constructor
  · intro G
    have X : record 2 52 := (stage2 _).mpr (by decide)
    have Y : record 2 43 := (stage2 _).mpr (by decide)
    have A : record 3 43 := (stage3 _).mpr (by decide)
    have Z : record 2 332 := (stage2 _).mpr (by decide)
    constructor
    · by_contra E
      have U : equal h 17 3 43 332 := by
        intro i I H
        interval_cases i
        · rfl
        · rfl
        · contradiction
      have V := (G _ _ Y Z U).mp A
      exact (by decide : ¬332%4913=43) ((stage3 _).mp V)
    · by_contra E
      have U : equal h 17 3 43 52 := by
        intro i I H
        interval_cases i
        · exact (E (.inl H)).elim
        · exact (E (.inr H)).elim
        · rfl
      have V := (G _ _ Y X U).mp A
      exact (by decide : ¬52%4913=43) ((stage3 _).mp V)
  · rintro ⟨C,B⟩ x y X Y H
    rw [Rivals.test_exact x X,Rivals.test_exact y Y]
    have W := H 2 (by decide) C
    rw [latest,latest] at W
    rw [W]
    rcases B with M|M
    · have V := H 0 (by decide) M
      change x%17/1=y%17/1 at V
      rw [Nat.div_one,Nat.div_one] at V
      unfold Rivals.nine digit
      rw [V]
    · rw [←middle _ X,←middle _ Y,H 1 (by decide) M]

end DigitSight
