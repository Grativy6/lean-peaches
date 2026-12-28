import SharedLift
namespace Lift
abbrev Schedules := List Nat → Prop
abbrev Tag := Nat → Nat
def meter (N t i : Nat) := (i+t)/N
def trace (N : Nat) (ts : List Nat) (i : Nat) := ts.map (fun t => meter N t i)
def score (N : Nat) (ts : List Nat) (i : Nat) := (trace N ts i).sum
def splits (N i j t : Nat) := i+t%N<N ∧ N≤j+t%N
def separates (N i j : Nat) (ts : List Nat) := ∃ t∈ts, splits N i j t
def windows (N K : Nat) (menu : Schedules) :=
  ∀ ts, menu ts → ∀ i, i+K<N → separates N i (i+K) ts
def offered (N K : Nat) (menu : Schedules) :=
  ∃ label : Tag, (∀ i,i<N → label i<K) ∧
  ∀ ts, menu ts → ∀ i j,i<N → j<N →
    trace N ts i=trace N ts j → label i=label j → i=j
def readable (N K : Nat) (menu : Schedules) :=
  ∀ ts, menu ts → ∀ i j,i<N → j<N →
    score N ts i=score N ts j → i%K=j%K → i=j

variable {N K i j k t : Nat} {ts : List Nat} {menu : Schedules}

theorem rise (t : Nat) (le : i≤j) : meter N t i≤meter N t j :=
  Nat.div_le_div_right (Nat.add_le_add_right le _)

theorem cut (t : Nat) (le : i≤j) (hi : j<N) :
    meter N t i<meter N t j ↔ splits N i j t := by
  have p := TraceLower.meter_value t (⟨i,by omega⟩ : Fin N)
  have q := TraceLower.meter_value t (⟨j,hi⟩ : Fin N)
  change meter N t i=t/N+(if N-t%N≤i then 1 else 0) at p
  change meter N t j=t/N+(if N-t%N≤j then 1 else 0) at q
  rw [p,q];unfold splits;split <;> split <;> omega

theorem grows (ts : List Nat) (le : i≤j) : score N ts i≤score N ts j := by
  induction ts with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    change meter N t i+score N ts i≤meter N t j+score N ts j
    exact Nat.add_le_add (rise t le) ih

theorem strict (le : i≤j) (hi : j<N) (hit : separates N i j ts) :
    score N ts i<score N ts j := by
  induction ts with
  | nil => obtain ⟨_,h,_⟩ := hit;contradiction
  | cons t ts ih =>
    change meter N t i+score N ts i<meter N t j+score N ts j
    obtain ⟨v,mem,yes⟩ := hit
    rcases List.mem_cons.mp mem with rfl|inside
    · exact Nat.add_lt_add_of_lt_of_le ((cut v le hi).mpr yes) (grows ts le)
    · exact Nat.add_lt_add_of_le_of_lt (rise _ le) (ih ⟨_,inside,yes⟩)

theorem silent (le : i≤j) (hi : j<N) (miss : ¬separates N i j ts) :
    trace N ts i=trace N ts j := by
  apply List.map_congr_left
  intro t mem
  apply Nat.le_antisymm (rise _ le)
  exact Nat.le_of_not_gt (fun lt => miss ⟨_,mem,(cut _ le hi).mp lt⟩)

theorem ceiling {label : Tag} (range : ∀ k,k≤K → label k<K)
    (inj : ∀ p q,p≤K → q≤K → label p=label q → p=q) : False := by
  have nd : ((List.range (K+1)).map label).Nodup := by
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj eq
    simp only [List.getElem_map,List.getElem_range] at eq
    simp only [List.length_map,List.length_range] at hi hj
    exact inj _ _ (by omega) (by omega) eq
  have sub : (List.range (K+1)).map label ⊆ List.range K := by
    intro y mem
    obtain ⟨k,lt,rfl⟩ := List.mem_map.mp mem
    exact List.mem_range.mpr (range _ (Nat.le_of_lt_succ (List.mem_range.mp lt)))
  have := nd.length_le_of_subset sub
  simp at this;omega

theorem needed (h : offered N K menu) : windows N K menu := by
  obtain ⟨label,fit,ok⟩ := h
  intro ts use i last
  apply Classical.byContradiction;intro miss
  have all (p : Nat) (lp : p≤K) : trace N ts i=trace N ts (i+p) := by
    apply silent (by omega) (by omega)
    rintro ⟨t,mem,l,r⟩
    exact miss ⟨t,mem,l,by omega⟩
  apply ceiling (K:=K) (label:=fun p => label (i+p))
  · exact fun _ le => fit _ (by omega)
  intro p q lp lq eq
  exact Nat.add_left_cancel (ok ts use _ _ (by omega) (by omega)
    ((all p lp).symm.trans (all q lq)) eq)

theorem sameDigit (_pos : 0<K) (le : i<j) (eq : i%K=j%K) : i+K≤j := by
  have p := Nat.mod_add_div i K
  have q := Nat.mod_add_div j K
  have h := Nat.lt_of_mul_lt_mul_left (show K*(i/K)<K*(j/K) by omega)
  have := Nat.mul_le_mul_left K h
  rw [Nat.mul_succ] at this;omega

theorem usable (pos : 0<K) (h : windows N K menu) : readable N K menu := by
  intro ts use i j li lj scoreEq digitEq
  have check (a b : Nat) (lt : a<b) (hb : b<N) (e : a%K=b%K) :
      score N ts a<score N ts b := by
    have step := sameDigit pos lt e
    exact Nat.lt_of_lt_of_le (strict (Nat.le_add_right a K) (by omega)
      (h ts use a (by omega))) (grows ts step)
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · have := check i j lt lj digitEq;omega
  · exact eq
  · have := check j i gt li digitEq.symm;omega

theorem send (pos : 0<K) (h : readable N K menu) : offered N K menu := by
  refine ⟨fun i => i%K,fun _ _ => Nat.mod_lt _ pos,?_⟩
  intro ts use i j li lj eq
  exact h ts use i j li lj (congrArg List.sum eq)

theorem windowPrice (N K : Nat) (menu : Schedules) (pos : 0<K) :
    offered N K menu ↔ windows N K menu :=
  ⟨needed,fun h => send pos (usable pos h)⟩

end Lift
