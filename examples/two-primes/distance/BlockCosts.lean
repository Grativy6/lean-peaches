import ManyGreen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-! A family attaining the m+1 bound. Write m = n+1. There are two
Quiet stops for each Green. The more expensive one answers even. -/
namespace PrimeWorkshop.Blocks
open Many CleanPeaches.FirstDifferent

abbrev Index (n : ℕ) := Fin (n+1)
abbrev Candidate (n : ℕ) := Index n × Bool

variable {n : ℕ}

/-- Excess over the cost 3 paid on every crossing. -/
def light (i : Index n) := 2926 * (n-i.val)
def heavy (i : Index n) := 27 + 2926 * (n+1+i.val*i.val)
def localFee (q : Candidate n) := if q.2 then heavy q.1 else light q.1
def peak (n : ℕ) := 27 + 2926 * (n+1+n*n)
def spacing (n : ℕ) := 2926 * (10*(n+1)^2)
def bound (n : ℕ) := 2 * peak n + 4*n*(2926*n) + 1

def green (i : Index n) := 10 + spacing n * i.val
def quiet (q : Candidate n) := green q.1 + 3 + localFee q
def price (i : Index n) (q : Candidate n) :=
  (green i - quiet q + (quiet q - green i)) - 3

theorem light_le (i : Index n) : light i < heavy i := by
  unfold light heavy
  omega

theorem max_fee (q : Candidate n) : localFee q ≤ peak n := by
  have h := Nat.mul_le_mul q.1.is_le q.1.is_le
  unfold localFee light heavy peak
  split <;> omega

theorem spaced (n : ℕ) : bound n + peak n + 6 ≤ spacing n := by
  unfold bound peak spacing
  nlinarith

theorem own (q : Candidate n) : price q.1 q = localFee q := by
  unfold price quiet
  omega

theorem far (i : Index n) (q : Candidate n) (ne : i ≠ q.1) :
    bound n ≤ price i q := by
  have := max_fee q
  have := spaced n
  unfold price quiet green
  rcases lt_or_gt_of_ne (show i.val ≠ q.1.val from fun h => ne (Fin.ext h)) with h|h
  · have len := Nat.mul_le_mul_left (spacing n) (show i.val+1 ≤ q.1.val from h)
    rw [Nat.mul_add,Nat.mul_one] at len
    omega
  · have len := Nat.mul_le_mul_left (spacing n) (show q.1.val+1 ≤ i.val from h)
    rw [Nat.mul_add,Nat.mul_one] at len
    omega

theorem absolute (i : Index n) (q : Candidate n) :
    3 + price i q = green i - quiet q + (quiet q - green i) := by
  by_cases same : i = q.1
  · rw [same,own,quiet]; omega
  · have h := far i q same
    unfold price bound at *
    omega

theorem local_le (i : Index n) (q : Candidate n) : localFee q ≤ price i q := by
  by_cases same : i = q.1
  · rw [same,own]
  · have h := far i q same
    have := max_fee q
    unfold bound at *
    omega

theorem light_floor (q : Candidate n) : light q.1 ≤ localFee q := by
  unfold localFee
  split
  · exact (light_le q.1).le
  · exact le_rfl

def board (n : ℕ) : Many.Board (Index n) (Candidate n) where
  g := Fin.last n
  gs := (List.finRange n).map Fin.castSucc
  u := (Fin.last n,false)
  qs := ((List.finRange (n+1)).flatMap fun i => [(i,false),(i,true)]).filter
    fun q => q != (Fin.last n,false)
  base := 3
  edge := price
  zero := by
    have h := own (n := n) (Fin.last n,false)
    simpa [localFee,light] using h

theorem count (n : ℕ) : (board n).greens.length = n+1 := by
  simp [Board.greens,board]

theorem has_green (i : Index n) : i ∈ (board n).greens := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [Board.greens,board]
  · exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩))

theorem has_quiet (q : Candidate n) : q ∈ (board n).quiet := by
  by_cases e : q = (Fin.last n,false)
  · exact List.mem_cons.mpr (.inl e)
  refine List.mem_cons.mpr (.inr (List.mem_filter.mpr ⟨?_,bne_iff_ne.mpr e⟩))
  refine List.mem_flatMap.mpr ⟨q.1,List.mem_finRange _,?_⟩
  rcases q with ⟨i,_|_⟩ <;> simp

theorem approach (q : Candidate n) : (board n).paid q = localFee q := by
  have h : (board n).paid q ≤ price q.1 q := offer (fun i => price i q) (has_green q.1)
  obtain ⟨i,_,eq⟩ := pick (fun i => price i q) (board n).g (board n).gs
  exact le_antisymm (h.trans (own q).le) ((local_le i q).trans eq.le)

/-- Up to a ceiling larger than all our test prices, leaving the local
group never helps. Clipping is confined to the proof of this comparison. -/
theorem clipped (n k : ℕ) :
    (∀ i : Index n, min (bound n) ((board n).tail k (.inl i)) =
      min (bound n) (k * light i)) ∧
    (∀ q : Candidate n, min (bound n) ((board n).tail (k+1) (.inr q)) =
      min (bound n) (localFee q + k*light q.1)) := by
  suffices right : ∀ n k : ℕ,
      (∀ i : Index n, min (bound n) ((board n).tail k (.inl i)) =
        min (bound n) (k*light i)) →
      ∀ q : Candidate n, min (bound n) ((board n).tail (k+1) (.inr q)) =
        min (bound n) (localFee q + k*light q.1) by
    have left (t : ℕ) (i : Index n) : min (bound n) ((board n).tail t (.inl i)) =
        min (bound n) (t*light i) := by
      induction t using Nat.strong_induction_on generalizing i with
      | ind t ih =>
        match t with
        | 0 => simp [Board.tail]
        | 1 =>
          rw [Board.tail]
          simp only [Board.tail,Nat.add_zero,Nat.one_mul]
          have lo := offer (fun q => (board n).edge i q) (has_quiet (i,false))
          have up : (board n).edge i (i,false) = light i := own (i,false)
          obtain ⟨q,_,eq⟩ := pick (fun q => (board n).edge i q) (board n).u (board n).qs
          have low : min (bound n) (light i) ≤ (board n).edge i q := by
            by_cases e : i = q.1
            · rw [e]
              exact (min_le_right ..).trans ((light_floor q).trans (local_le q.1 q))
            · exact (min_le_left ..).trans (far i q e)
          omega
        | t+2 =>
          have h := right n t (ih t (by omega))
          rw [Board.tail]
          let f := fun q => (board n).edge i q + (board n).tail (t+1) (.inr q)
          have small := offer f (has_quiet (i,false))
          have up : (board n).edge i (i,false) = light i := own (i,false)
          have easy : min (bound n) ((board n).tail (t+1) (.inr (i,false))) =
              min (bound n) (light i + t*light i) := h (i,false)
          obtain ⟨q,_,eq⟩ := pick f (board n).u (board n).qs
          have hq := h q
          have ne : i ≠ q.1 → bound n ≤ (board n).edge i q := far i q
          change min (bound n) (least f (board n).u (board n).qs) = _
          rw [Nat.add_mul]
          dsimp only [f] at *
          by_cases e : i = q.1
          · subst i
            have lower : localFee q ≤ (board n).edge q.1 q := local_le _ _
            have := light_floor q
            omega
          · have := ne e
            omega
    exact ⟨left k,right n k (left k)⟩
  intro n k green_cost q
  rw [Board.tail]
  let f := fun i => (board n).edge i q + (board n).tail k (.inl i)
  change min (bound n) (least f (board n).g (board n).gs) = _
  have near := offer f (has_green q.1)
  have home : (board n).edge q.1 q = localFee q := own q
  obtain ⟨i,_,eq⟩ := pick f (board n).g (board n).gs
  have ih := green_cost q.1
  dsimp only [f] at *
  by_cases same : i = q.1
  · subst i
    omega
  · have farAway : bound n ≤ (board n).edge i q := far i q same
    omega

#print axioms absolute
#print axioms approach
#print axioms clipped
end PrimeWorkshop.Blocks
