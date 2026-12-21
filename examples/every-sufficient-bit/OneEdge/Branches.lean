import OneEdge.Broadcast

/-!
# A graph for each binary word
The path has k + t + 4 vertices. Attach a four-vertex branch at each
of positions 2 through k+1. The optional tip edges encode the word.
The extra t vertices let us hit every sufficiently large graph order.
-/
namespace OneEdge.Branch
open SimpleGraph Finset

inductive Role | observer | fork | tipX | tipY deriving DecidableEq
open Role
instance : Fintype Role := ⟨{observer, fork, tipX, tipY}, by intro u; cases u <;> simp⟩

abbrev PathIndex (k t : ℕ) := Fin (k+t+4)
abbrev W (k t : ℕ) := PathIndex k t ⊕ (Fin k × Role)
variable {k t : ℕ}

abbrev p (j : PathIndex k t) : W k t := .inl j
abbrev arm (i : Fin k) (u : Role) : W k t := .inr (i,u)
def root (i : Fin k) : PathIndex k t := ⟨i.val+2,by omega⟩

def internal (bit : Bool) : Role → Role → Prop
  | observer, fork | fork, observer | fork, tipX | fork, tipY
  | tipX, fork | tipY, fork => True
  | tipX, tipY | tipY, tipX => bit = true
  | _, _ => False

def edge (s : Bits k) : W k t → W k t → Prop
  | .inl j, .inl h => j.val+1 = h.val ∨ h.val+1 = j.val
  | .inl j, .inr (i,u) | .inr (i,u), .inl j => j = root i ∧ u = observer
  | .inr (i,u), .inr (j,v) => i = j ∧ internal (s i) u v

def net (t : ℕ) (s : Bits k) : SimpleGraph (W k t) where
  Adj := edge s
  symm := by
    constructor
    rintro (j | ⟨i,u⟩) (h | ⟨l,v⟩)
    · simp [edge, or_comm]
    · exact id
    · exact id
    · simp only [edge]
      rintro ⟨rfl,b⟩
      exact ⟨rfl,by cases u <;> cases v <;> exact b⟩
  loopless := by
    constructor
    rintro (j | ⟨i,u⟩)
    · simp [edge]
    · cases u <;> simp [edge,internal]

noncomputable instance (t : ℕ) (s : Bits k) : DecidableRel (net t s).Adj :=
  fun _ _ => Classical.propDecidable _

variable (t) (s : Bits k)

theorem size (k : ℕ) : Fintype.card (W k t) = 5*k+t+4 := by
  have h : Fintype.card Role = 4 := by decide
  simp [W,PathIndex,Fintype.card_sum,Fintype.card_prod,h]
  omega

theorem neighbors (v w : W k t) : w ∈ (net t s).neighborFinset v ↔ edge s v w := by
  rw [mem_neighborFinset]
  rfl

theorem pathReach (j : PathIndex k t) : (net t s).Reachable (p 0) (p j) := by
  induction j using Fin.induction with
  | zero => exact Reachable.refl _
  | succ j ih =>
    have e : (net t s).Adj (p j.castSucc) (p j.succ) := Or.inl rfl
    exact ih.trans e.reachable

theorem connected : (net t s).Connected := by
  have walk (v : W k t) : (net t s).Reachable (p 0) v := by
    rcases v with j | ⟨i,u⟩
    · exact pathReach t s j
    have e : (net t s).Adj (p (root i)) (arm i observer) := ⟨rfl,rfl⟩
    have f : (net t s).Adj (arm i observer) (arm i fork) := ⟨rfl,trivial⟩
    have ho := (pathReach t s _).trans e.reachable
    have hf := ho.trans f.reachable
    cases u
    · exact ho
    · exact hf
    · exact hf.trans (show (net t s).Adj (arm i fork) (arm i tipX) from ⟨rfl,trivial⟩).reachable
    · exact hf.trans (show (net t s).Adj (arm i fork) (arm i tipY) from ⟨rfl,trivial⟩).reachable
  let _ : Nonempty (W k t) := ⟨p 0⟩
  exact ⟨fun u v => (walk u).symm.trans (walk v)⟩

def armList (i : Fin k) : Role → Finset (W k t)
  | observer => {p (root i), arm i fork}
  | fork => {arm i observer,arm i tipX,arm i tipY}
  | tipX => if s i then {arm i fork,arm i tipY} else {arm i fork}
  | tipY => if s i then {arm i fork,arm i tipX} else {arm i fork}

theorem armNeighbors (i : Fin k) (u : Role) :
    (net t s).neighborFinset (arm i u) = armList t s i u := by
  ext w
  rw [neighbors]
  rcases w with j | ⟨j,v⟩
  · cases u <;> cases he : s i <;> simp [armList,arm,p,edge,he]
  · cases u <;> cases v <;> cases he : s i <;>
      simp [armList,arm,p,edge,internal,he,eq_comm]

theorem armDegree (i : Fin k) (u : Role) :
    (net t s).degree (arm i u) =
    (match u with
      | observer => 2
      | fork => 3
      | _ => if s i then 2 else 1) := by
  rw [← card_neighborFinset_eq_degree,armNeighbors]
  cases u <;> cases he : s i <;> simp [armList,arm,p,he]

def port (j : PathIndex k t) : W k t → Fin 3
  | .inl h => if h.val < j.val then 0 else 1
  | .inr _ => 2

theorem pathBound (j : PathIndex k t) : (net t s).degree (p j) ≤ 3 := by
  rw [← card_neighborFinset_eq_degree]
  have h : Set.InjOn (port t j) ((net t s).neighborFinset (p j) : Set (W k t)) := by
    intro u hu v hv he
    rw [mem_coe,neighbors] at hu hv
    rcases u with a | ⟨i,x⟩ <;> rcases v with b | ⟨l,y⟩
    all_goals simp [edge,port,root,Fin.ext_iff] at hu hv he ⊢
    all_goals try split_ifs at he
    all_goals first | omega | grind
  simpa using card_le_card_of_injOn (port t j) (t := univ) (fun x _ => mem_univ _) h

theorem maxBound : (net t s).maxDegree ≤ 3 := by
  apply maxDegree_le_of_forall_degree_le
  rintro (j | ⟨i,u⟩)
  · exact pathBound t s j
  · rw [armDegree]; cases u <;> simp
    all_goals split <;> decide

theorem minOne : (net t s).minDegree = 1 := by
  have h : (net t s).neighborFinset (p 0) = {p 1} := by
    ext v
    rw [neighbors]
    rcases v with j | ⟨i,u⟩
    · simp only [edge,p,mem_singleton,Sum.inl.injEq,Fin.ext_iff]
      have hz : (0 : PathIndex k t).val = 0 := rfl
      have ho : (1 : PathIndex k t).val = 1 := by simp
      omega
    · simp [edge,p,root,Fin.ext_iff]
  have hn := size t k
  exact (leafFlag _ (connected t s) (by omega)).mpr
    ⟨p 0, by rw [← card_neighborFinset_eq_degree,h,card_singleton]⟩
end OneEdge.Branch
