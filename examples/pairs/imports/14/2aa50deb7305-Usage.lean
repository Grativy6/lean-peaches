import Orders

namespace Usage
open Track Orders

def ledger (s : Plan) := (List.range 17).map (tag s)
def uses (s : Plan) (a : Nat) :=
  if h : a<17 then Turns.uses (plan s) 16 ⟨a,h⟩ else 0
def identical (s v : Plan) := ∀ a, a<17 → uses s a = uses v a
def stock (s : Plan) := ∀ a, a<17 → (ledger s).count a=1

theorem within (s : Plan) (i : Nat) : tag s i<17 := by
  unfold tag
  split
  · decide
  exact Nat.mod_lt _ (by decide)

theorem inside (s : Plan) (a : Nat) (h : a ∈ ledger s) : a<17 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact within _ _

theorem injective (s : Plan) (V : valid s) (i j : Nat) (l : i<17) (u : j<17)
    (h : tag s i = tag s j) : i=j := by
  rcases Nat.lt_or_ge i j with lt|ge
  · exact False.elim (V _ _ lt (by omega) h)
  rcases Nat.lt_or_ge j i with lt|a
  · exact False.elim (V _ _ lt (by omega) h.symm)
  omega

theorem char (s : Plan) : valid s ↔ (ledger s).Nodup := by
  constructor
  · intro V
    suffices d : ∀ l : List Nat, l.Nodup → (∀ i ∈ l, i<17) → (l.map (tag s)).Nodup from
      d _ List.nodup_range (fun _ h => List.mem_range.mp h)
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro e f
      obtain ⟨fresh,q⟩ := List.nodup_cons.mp e
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih q (fun i h => f i (List.mem_cons_of_mem _ h))⟩
      intro bad
      obtain ⟨b,h,u⟩ := List.mem_map.mp bad
      have eq := injective s V b a (f b (by simp [h])) (f a (by simp)) u
      exact fresh (eq ▸ h)
  · intro d i j l h e
    have V : i<(ledger s).length := by simp [ledger];omega
    have W : j<(ledger s).length := by simp [ledger];omega
    have eq : (ledger s)[i] = (ledger s)[j] := by
      simp only [ledger,List.getElem_map,List.getElem_range]
      exact e
    exact Nat.ne_of_lt l (d.getElem_inj.mp eq)

theorem stock_iff (s : Plan) : valid s ↔ stock s := by
  rw [char]
  constructor
  · intro D a A
    have all : a ∈ ledger s := by
      apply Decidable.byContradiction
      intro miss
      have h := List.nodup_cons.mpr ⟨miss,D⟩
      have sub : a::ledger s ⊆ List.range 17 := by
        intro z hz
        apply List.mem_range.mpr
        rcases List.mem_cons.mp hz with rfl|h
        · exact A
        · exact inside _ _ h
      have bad := h.length_le_of_subset sub
      simp [ledger] at bad
    exact D.count.trans (ite_eq_left all)
  · intro S
    have c (a : Nat) : (ledger s).count a≤1 := by
      by_cases e : a ∈ ledger s
      · exact Nat.le_of_eq (S a (inside s a e))
      rw [List.count_eq_zero.mpr e]
      decide
    suffices a : ∀ l : List Nat, (∀ i, l.count i≤1) → l.Nodup from a _ c
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro h
      rw [List.nodup_cons]
      constructor
      · intro E
        have p := h a
        have t := List.count_pos_iff.mpr E
        simp at p
        omega
      · apply ih
        intro i
        have p := h i
        rw [List.count_cons] at p
        omega

theorem actual (s : Plan) (n a : Nat) (l : a<17) :
    ((List.range n).map (fun i => tag s (i+1))).count a = Turns.uses (plan s) n ⟨a,l⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.count_append,ih,Turns.uses]
    congr 1
    have eq : ⟨a,l⟩ = plan s n ↔ tag s (n+1)=a := by
      rw [Fin.ext_iff]
      simp [tag,plan,eq_comm]
    simp [List.count_cons,Counts.unit,eq]

theorem first (s : Plan) (a : Nat) (l : a<17) :
    (ledger s).count a=uses s a + (if a=0 then 1 else 0) := by
  rw [ledger,show 17=16+1 by decide,List.range_succ_eq_map,List.map_cons,List.map_map,List.count_cons]
  change ((List.range 16).map (fun i => tag s (i+1))).count a + _ = _
  rw [actual _ _ _ l,uses,dite_eq_left l]
  apply congrArg (fun x => Turns.uses (plan s) 16 ⟨a,l⟩ + x)
  cases a <;> rfl

theorem counts (s : Plan) : valid s ↔ identical s descending := by
  have d := (stock_iff _).mp endpoints.1
  rw [stock_iff]
  constructor
  · intro h a l
    have u := d a l
    have w := h a l
    rw [first _ _ l] at u w
    omega
  · intro h a l
    rw [first _ _ l,h a l,← first _ _ l]
    exact d a l

theorem unchanged (s : Plan) (t : Nat) (V : valid s) (T : neighbor t) : identical s (swap s t) :=
  fun a l => ((counts s).mp V a l).trans (((counts _).mp (preserved T V)) a l).symm
end Usage
