import TenSamples

namespace Window.Live
open Window.Warning Window.Warning.Lift Window.K Finset

-- Exactly d binary questions on each path. Shorter paths may be padded.
-- A query reads one chosen coordinate of the parity record.
inductive Plan : ℕ → Type
  | leaf : Plan 0
  | ask {d : ℕ} (offset : ℕ) (yes no : Plan d) : Plan (d+1)

def walk {d : ℕ} (p : Plan d) (line : ℕ → ℕ) : List Bool := match p with
  | .leaf => []
  | .ask t yes no => if line t=1 then true :: walk yes line else false :: walk no line

def record {k d : ℕ} (p : Plan d) (n : ℕ) := walk p (Trace k 1 n)

theorem record_parity (k : ℕ) {d : ℕ} (p : Plan d) :
    FromParity (record (k:=k) p) k := fun _ _ e => congrArg (walk p) e

theorem serial {k d : ℕ} (hk : 0<k) (p : Plan d) :
    Predict (record (k:=k) p) k (k+1) 2 ↔ Only k ∧ Distinguishes (record (k:=k) p) k :=
  inspect hk (record_parity k p)

def row (i : Fin 15) := 15+i.val
def observations {d : ℕ} (p : Plan d) (i : Fin 15) := record (k:=14) p (row i)

theorem yes_bound (S : Finset (Fin 15)) (t : ℕ) :
    (S.filter fun i => Trace 14 1 (row i) t=1).card ≤ 2 := by
  let w (i : Fin 15) := Trace 14 1 (row i) t
  have u := sum_le_sum_of_subset (f:=w) (subset_univ (S.filter fun i => w i=1))
  have e : (∑ i ∈ S.filter (fun i => w i=1), w i) =
      (S.filter fun i => w i=1).card := by
    rw [sum_congr rfl (g:=fun _ => (1:ℕ)) (fun _ h => (mem_filter.mp h).2)]
    simp
  rw [e] at u
  exact u.trans (marks t)

-- At depth 0 at most one row survives. At the first question at most
-- two leaves survive. Each further question can peel off at most two.
theorem tree_bound {d : ℕ} (p : Plan d) (S : Finset (Fin 15))
    (inj : Set.InjOn (observations p) S) : S.card ≤ max 1 (2*d) := by
  induction p generalizing S with
  | leaf =>
    apply le_trans _ (le_max_left _ _)
    exact card_le_one.mpr (fun _ a _ b => inj a b rfl)
  | @ask d t yes no ih jh =>
    let mark (i : Fin 15) := Trace 14 1 (row i) t=1
    let left := S.filter mark
    let right := S.filter (fun i => ¬mark i)
    have ya : Set.InjOn (observations yes) left := by
      intro i hi j hj eq
      obtain ⟨a,b⟩ := mem_filter.mp hi
      obtain ⟨c,e⟩ := mem_filter.mp hj
      apply inj a c
      change walk (.ask t yes no) (Trace 14 1 (row i)) = walk (.ask t yes no) (Trace 14 1 (row j))
      rw [walk,walk,ite_eq_left b,ite_eq_left e]
      exact congrArg (true :: ·) eq
    have na : Set.InjOn (observations no) right := by
      intro i hi j hj eq
      obtain ⟨a,b⟩ := mem_filter.mp hi
      obtain ⟨c,e⟩ := mem_filter.mp hj
      apply inj a c
      change walk (.ask t yes no) (Trace 14 1 (row i)) = walk (.ask t yes no) (Trace 14 1 (row j))
      rw [walk,walk,ite_eq_right b,ite_eq_right e]
      exact congrArg (false :: ·) eq
    have size : left.card+right.card=S.card := card_filter_add_card_filter_not mark
    have small : left.card≤2 := yes_bound S t
    have a := ih _ ya
    have b := jh _ na
    omega

theorem eight_floor {d : ℕ} (p : Plan d) (ok : Predict (record (k:=14) p) 14 15 2) :
    8≤d := by
  have sep := ((serial (by decide : 0<14) p).mp ok).2
  have bound := tree_bound p univ (by
    intro i _ j _ e
    have h := sep (15+i.val) (by omega) (by omega) (15+j.val) (by omega) (by omega) e
    exact Fin.ext (by omega))
  rw [card_univ,Fintype.card_fin] at bound
  omega

end Window.Live
