import Inspect

namespace SmallMessages
open Candidates Inspect
set_option maxHeartbeats 20000000
set_option maxRecDepth 8192


-- A finite list of distinct possibilities needs at least as many message values.
theorem capacity_law {α : Type} (l : List α) (d : l.Nodup) (f : α → Nat) (slots : Nat)
    (bound : ∀ t, t∈l → f t < slots)
    (separate : ∀ t s, t∈l → s∈l → f t = f s → t=s) : l.length ≤ slots := by
  have nd : (l.map f).Nodup := List.pairwise_map.mpr
    (List.Pairwise.imp_of_mem (fun ha hb h e => h (separate _ _ ha hb e)) d)
  have sub : l.map f ⊆ List.range slots := by
    intro x hx
    obtain ⟨t,i,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (bound t i)
  simpa only [List.length_map,List.length_range] using nd.length_le_of_subset sub

def pos (x : Code) : List Code → Nat
  | [] => 0
  | y::ys => if x=y then 0 else pos x ys+1

theorem position_law (x : Code) (l : List Code) (i : x∈l) :
    pos x l < l.length ∧ l[pos x l]? = some x := by
  induction l with
  | nil => cases i
  | cons y ys ih =>
    by_cases e : x=y
    · subst x
      simp [pos]
    · obtain ⟨b,r⟩ := ih ((List.mem_cons.mp i).resolve_left e)
      simp only [pos,ite_eq_right e,List.length_cons,List.getElem?_cons_succ]
      exact ⟨Nat.succ_lt_succ b,r⟩

-- A single known pool, optionally accompanied by one actual observer record.
def compatible (u : Nat) (r : Option Nat) (t : Code) :=
  (t.1 == u) && (match r with | none => true | some x => (rows t).contains x)
def choices (u : Nat) (r : Option Nat) := quartets.filter (compatible u r)

theorem choices_law (u : Nat) (r : Option Nat) (t : Code) :
    t∈choices u r ↔ t∈quartets ∧ t.1=u ∧ ∀ x, r=some x → x∈rows t := by
  cases r <;> simp [choices,compatible]

theorem distinct_law (u : Nat) (r : Option Nat) : (choices u r).Nodup :=
  List.Pairwise.filter _ Inspect.totals_law.1

theorem bare_law (u : Nat) : (choices u none).length = multiplicity u := by
  unfold choices compatible multiplicity
  simp

theorem width_law (b : Nat) : 5 ≤ 2^b ↔ 3 ≤ b := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro e
    have m := Nat.pow_le_pow_right (n:=2) (by decide) (show b≤2 by omega)
    omega
  · intro h
    exact Nat.le_trans (by decide : 5≤2^3) (Nat.pow_le_pow_right (by decide) h)

theorem pair_law (b : Nat) : 2 ≤ 2^b ↔ 1 ≤ b := by
  cases b with
  | zero => decide
  | succ n =>
    exact iff_of_true (Nat.pow_le_pow_right (n:=2) (by decide)
      (show 1≤n+1 by omega)) (by omega)
end SmallMessages
