import Columns
namespace Columns

/-- A named report may number its headlines in any order, but equal
headlines must contain the ledgers between them. -/
def ordered (N : Nat) (v : Head) :=
  ∀ x y z, x ≤ y → y ≤ z → z < N → v x = v z → v x = v y
def edges (N : Nat) (v : Head) : Line :=
  fun i => decide (0 < i ∧ i < N ∧ v (i-1) ≠ v i)
def rewriteable (N k : Nat) (v : Head) :=
  ∃ f, legal N k f ∧ ∀ x < N, ∀ y < N, label f x = label f y ↔ v x = v y

theorem read {N : Nat} {v : Head} (h : ordered N v) {x y : Nat} (l : x ≤ y) (r : y < N) :
    label (edges N v) x = label (edges N v) y ↔ v x = v y := by
  rw [separate _ l]
  constructor
  · intro b
    induction y with
    | zero => rw [show x = 0 by omega]
    | succ z ih =>
      by_cases e : x=z+1
      · rw [e]
      have last : v z = v (z+1) := by
        apply Decidable.byContradiction
        intro m
        apply b (z+1) (by omega) (by omega)
        simp [edges,r,m]
      exact (ih (by omega) (by omega) (fun i a j => b i a (by omega))).trans last
  · intro same i a b t
    have u := h x (i-1) y (by omega) (by omega) r same
    have w := h x i y (by omega) b r same
    exact (of_decide_eq_true (p := 0 < i ∧ i < N ∧ v (i-1) ≠ v i) t).2.2 (u.symm.trans w)

theorem rename {N k : Nat} {v : Head} (pos : 0 < k) (kn : k ≤ N) :
    rewriteable N k v ↔ ordered N v ∧ quiet N k v := by
  constructor
  · rintro ⟨f,l,e⟩
    constructor
    · intro x y z a b c d
      have r := (e x (by omega) z c).mpr d
      exact (e x (by omega) y (by omega)).mp
        ((separate f a).mpr (fun i u w => (separate f (by omega : x≤z)).mp r i u (by omega)))
    · intro x h
      obtain ⟨a,w,t,g,b⟩ := quiet_of pos kn l x h
      exact ⟨a,w,t,g,fun y r j => (e x h y (by omega)).mp (b y r j)⟩
  · rintro ⟨order,safe⟩
    have bridge : ∀ x < N, ∀ y < N, label (edges N v) x = label (edges N v) y ↔ v x = v y := by
      intro x l y r
      rcases Nat.le_total x y with a|a
      · exact read order a r
      · rw [eq_comm,read order a l,eq_comm]
    refine ⟨edges N v,legal_of ?_ ?_,bridge⟩
    · intro x h
      obtain ⟨a,w,t,g,b⟩ := safe x h
      exact ⟨a,w,t,g,fun y r j => (bridge x h y (by omega)).mpr (b y r j)⟩
    · intro i hit
      simp only [edges,decide_eq_true_eq] at hit
      exact ⟨hit.1,hit.2.1⟩
end Columns
