import ClockOrder
namespace Stamp
open EveryTimestamp
abbrev Choice := Nat → Bool
variable {n i j k : Nat} {p e : Clock n}
abbrev leftR (p e : Clock n) := (endpoint p e 0).r
abbrev rightR (p e : Clock n) := (endpoint p e 1).r

-- true puts the entire penalty group before its explanations at this time.
def groupRank (p e : Clock n) (choice : Choice) (i : Nat) :=
  if choice (p.times i) then leftR p e i else rightR p e i

theorem bounds (p e : Clock n) (choice : Choice) (i : Nat) (hi : i<n) :
    leftR p e i≤groupRank p e choice i ∧ groupRank p e choice i≤rightR p e i := by
  have h : leftR p e i≤rightR p e i := aligned p e _ hi
  unfold groupRank;split <;> omega

theorem groupSorted (p e : Clock n) (choice : Choice) (le : i≤j) (hi : j<n) :
    groupRank p e choice i≤groupRank p e choice j := by
  have h := p.sorted _ _ le hi
  rcases Nat.eq_or_lt_of_le h with eq|lt
  · simp only [groupRank,leftR,rightR,endpoint,eq];exact Nat.le_refl _
  have sep : rightR p e i≤leftR p e j :=
    more _ _ (show p.times i+1≤p.times j+0 by omega)
  exact Nat.le_trans (bounds p e choice _ (show i<n by omega)).2
    (Nat.le_trans sep (bounds p e choice _ hi).1)

def grouped (p e : Clock n) (choice : Choice) : Order n where
  r := groupRank p e choice
  bound i hi := Nat.le_trans (bounds p e choice i hi).2 ((endpoint p e 1).bound i hi)
  sorted _ _ le hi := groupSorted p e choice le hi

def atomic (p e : Clock n) (k : Nat) := ∃ choice,Possible (grouped p e choice) k
def missing (p e : Clock n) (k : Nat) := attainable p e k ∧ ¬atomic p e k
def conflict (p e : Clock n) (k : Nat) :=
  ∃ i j,i<n ∧ j<n ∧ p.times i=p.times j ∧ n+i<rightR p e i+k ∧ leftR p e j+k≤j
def large (p e : Clock n) :=
  ∃ i j,i<n ∧ j<n ∧ p.times i=p.times j ∧ n+i+leftR p e j<rightR p e i+j

theorem permits (h : atomic p e k) : attainable p e k := by
  obtain ⟨choice,works⟩ := h
  refine ⟨grouped p e choice,(bridge _ _ _).mpr ⟨?_,?_⟩,works⟩
  · exact fun i hi => (bounds p e choice i hi).1
  · exact fun i hi => (bounds p e choice i hi).2

theorem gap (h : conflict p e k) : missing p e k := by
  obtain ⟨i,j,li,lj,same,high,low⟩ := h
  constructor
  · apply (clockRange _ _ _).mpr
    have lim : rightR p e i≤n := (endpoint p e 1).bound _ li
    refine ⟨by omega,fun z lz => ?_⟩
    constructor
    · change z+1≤rightR p e z+k
      by_cases l : z<i
      · omega
      have : rightR p e i≤rightR p e z := (endpoint p e 1).sorted i z (by omega) lz
      omega
    · change leftR p e z+k≤n+z
      by_cases l : z≤j
      · have : leftR p e z≤leftR p e j := (endpoint p e 0).sorted z j l lj
        omega
      have : leftR p e z≤n := (endpoint p e 0).bound z lz
      omega
  · rintro ⟨choice,yes⟩
    have all := ((pointwise _ _).mp ((possible_iff _ _).mp yes)).2
    have left : j+1≤groupRank p e choice j+k := (all _ lj).1
    have right : groupRank p e choice i+k≤n+i := (all _ li).2
    unfold groupRank at left right
    rw [same] at right
    cases c:choice (p.times j) <;> simp only [c,Bool.false_eq_true,↓reduceIte] at left right <;> omega

def needs (p e : Clock n) (k u : Nat) : Prop :=
  ∃ i,i<n ∧ p.times i=u ∧ n+i<rightR p e i+k
def choose (p e : Clock n) (k : Nat) : Choice :=
  fun u => (List.range n).any fun i => decide (p.times i=u ∧ n+i<rightR p e i+k)
theorem choiceSpec (p e : Clock n) (k u : Nat) :
    choose p e k u=true ↔ needs p e k u := by simp [choose,needs,List.any_eq_true]

theorem noGap (fits : attainable p e k) (safe : ¬conflict p e k) :
    Possible (grouped p e (choose p e k)) k := by
  obtain ⟨cap,valid⟩ := (clockRange _ _ _).mp fits
  apply (possible_iff _ _).mpr;apply (pointwise _ _).mpr
  refine ⟨cap,fun j lj => ?_⟩
  have bandAt : j+1≤rightR p e j+k ∧ leftR p e j+k≤n+j := valid j lj
  change j+1≤groupRank p e (choose p e k) j+k ∧ groupRank p e (choose p e k) j+k≤n+j
  unfold groupRank;split
  · rename_i yes
    obtain ⟨i,li,eq,hi⟩ := (choiceSpec _ _ _ _).mp yes
    exact ⟨Nat.lt_of_not_ge (fun le => safe ⟨i,j,li,lj,eq,hi,le⟩),bandAt.2⟩
  · rename_i no
    exact ⟨bandAt.1,Nat.le_of_not_gt (fun lt => no ((choiceSpec _ _ _ _).mpr ⟨j,lj,rfl,lt⟩))⟩

theorem lost (p e : Clock n) (k : Nat) : missing p e k ↔ conflict p e k := by
  refine ⟨?_,gap⟩
  rintro ⟨ok,none⟩
  exact Classical.byContradiction fun no => none ⟨_,noGap ok no⟩

theorem size (p e : Clock n) : (∃ k,missing p e k) ↔ large p e := by
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨i,j,l,r,s,u,v⟩ := (lost p e k).mp h
    exact ⟨i,j,l,r,s,by omega⟩
  · rintro ⟨i,j,l,r,s,h⟩
    have lim : rightR p e i≤n := (endpoint p e 1).bound i l
    exact ⟨j-leftR p e j,gap ⟨i,j,l,r,s,by omega,by omega⟩⟩
end Stamp
