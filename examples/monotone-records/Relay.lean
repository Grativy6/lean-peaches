import Backward

/- sim L s J i k asks whether i can match each strictly advancing
   challenge out of k. A challenge can reveal its destination. This
   alone does not certify a writer that sees only the next label. -/
namespace Relay
open Stride Backward

variable {α : Type} [DecidableEq α]

def entry (L : List α) (s : Bool) (J k : Nat)
    (tail : Nat → List Bool) (i : Nat) : Bool :=
  L.all fun a =>
    (choices L s J k a).all fun m =>
      if k<m then
        (choices L s J i a).any fun j => ((tail m)[j]?).getD false
      else true

def column (L : List α) (s : Bool) (J k : Nat) (tail : Nat → List Bool) :=
  (List.range L.length).map (entry L s J k tail)

def table (L : List α) (s : Bool) (J : Nat) :=
  fill [] (column L s J) 0 L.length

def sim (L : List α) (s : Bool) (J i k : Nat) :=
  ((table L s J k)[i]?).getD false

theorem recurrence {L : List α} {s J i k} (il : i<L.length) (kl : k<L.length) :
    sim L s J i k = true ↔
    ∀ a m, move L s J k a m → k < m →
      ∃ j, move L s J i a j ∧ sim L s J j m = true := by
  have eq := fixed (i:=0) (r:=L.length) [] (column L s J)
    (Nat.zero_le k) (by simpa using kl)
  change table L s J k = column L s J k (above [] k (table L s J)) at eq
  unfold sim
  rw [eq,column,List.getElem?_map,List.getElem?_range il]
  simp only [Option.map,Option.getD,entry,List.all_eq_true,member]
  constructor
  · intro g a m r lt
    have h := g a (List.mem_of_getElem? r.2.2.1) m r
    simpa only [ite_eq_left lt,List.any_eq_true,member,above] using h
  intro g a _ m r
  split
  · rename_i h
    simpa only [List.any_eq_true,member,above,ite_eq_left h] using g a m r h
  rfl

theorem simulation {L : List α} {s J i k} (il : i<L.length) (kl : k<L.length)
    (e : L[i]?=L[k]?) (h : sim L s J i k = true) :
    ∀ xs, reachable L s J k xs → reachable L s J i xs := by
  intro xs
  induction xs generalizing i k with
  | nil => exact fun _ => True.intro
  | cons a xs ih =>
    rintro ⟨m,r,w⟩
    by_cases eq : m=k
    · subst m
      exact ⟨i,stay (e.trans r.2.2.1),ih il kl e h w⟩
    have l := r.1
    obtain ⟨j,u,v⟩ := (recurrence il kl).mp h a m r (by omega)
    exact ⟨j,u,ih (reachable_label u) (reachable_label r)
      (u.2.2.1.trans r.2.2.1.symm) v w⟩

/-- A live writer for all words from k supplies the matching moves.
    The induction decreases on the remaining space above k. -/
theorem transfer {L : List α} {s J i k} (il : i<L.length) (kl : k<L.length)
    {r : Rule α} {prior}
    (g : ∀ xs, reachable L s J k xs → follows L s J r prior i xs) :
    sim L s J i k = true := by
  suffices ∀ n i k prior, L.length-k ≤ n → i<L.length → k<L.length →
      (∀ xs, reachable L s J k xs → follows L s J r prior i xs) →
      sim L s J i k = true from this L.length _ _ _ (by omega) il kl g
  intro n
  induction n with
  | zero => intro i k prior b _ l; omega
  | succ n ih =>
    intro i k prior b l h ok
    apply (recurrence l h).mpr
    intro a m v lt
    have p := (ok [a] ⟨m,v,True.intro⟩).1
    refine ⟨_,p,ih _ m (prior++[a]) (by omega) (reachable_label p) (reachable_label v) ?_⟩
    exact fun xs q => (ok (a::xs) ⟨m,v,q⟩).2

end Relay
