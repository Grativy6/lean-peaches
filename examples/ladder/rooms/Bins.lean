import Tag

/-! Which residue bins may be pooled? An equality of count tables
preserves each statistic that is constant within the pools. -/
namespace SevenCounters
open Finset Seven BinarySlices.Ticket LostDigits CleanPeaches.CorpusReceipt

abbrev Letter := Fin 7
def letter (x : ℕ) : Letter := ⟨x%7,by omega⟩
def bins {T : Type} [DecidableEq T] (f : Letter → T) (s : Finset ℕ) (i : T) :=
  ∑ x ∈ s, if f (letter x) = i then 1 else (0:ℕ)

def refines {U V : Type} (f : Letter → U) (g : Letter → V) :=
  ∀ x y, f x = f y → g x = g y

theorem factors {T V : Type} {f : Letter → T} {g : Letter → V} (h : refines f g) :
    ∃ u : T → V, ∀ x, u (f x) = g x := by
  classical
  let u : T → V := fun t => if p : ∃ x, f x = t then g p.choose else g 0
  refine ⟨u,?_⟩
  intro x
  have p : ∃ y, f y = f x := ⟨x,rfl⟩
  rw [show u (f x) = _ from dite_eq_left p]
  exact h _ _ p.choose_spec

theorem add_bins {T : Type} [Fintype T] [DecidableEq T]
    (f : Letter → T) (s : Finset ℕ) (w : T → ℕ) :
    ∑ i, w i * bins f s i = ∑ x ∈ s, w (f (letter x)) := by
  simp only [bins,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp

theorem transfer_bins {T : Type} [Fintype T] [DecidableEq T]
    {f : Letter → T} {s t : Finset ℕ} (eq : bins f s = bins f t)
    (w : Letter → ℕ) (h : refines f w) :
    (∑ x ∈ s, w (letter x)) = ∑ x ∈ t, w (letter x) := by
  obtain ⟨u,same⟩ := factors h
  have left := add_bins f s u
  rw [eq,add_bins] at left
  simpa only [same] using left.symm

theorem rebin {T V : Type} [Fintype T] [DecidableEq T] [DecidableEq V]
    {f : Letter → T} {g : Letter → V} {s t : Finset ℕ}
    (eq : bins f s = bins f t) (h : refines f g) :
    bins g s = bins g t := by
  funext i
  exact transfer_bins eq (fun x => if g x = i then 1 else 0)
    (fun x y e => congrArg (fun v => if v = i then (1:ℕ) else 0) (h x y e))

theorem same_size {T : Type} [Fintype T] [DecidableEq T]
    {f : Letter → T} {s t : Finset ℕ} (eq : bins f s = bins f t) : s.card = t.card := by
  simpa using transfer_bins eq (fun _ => 1) (fun _ _ _ => rfl)

def palette (w : Weights) (x : Letter) := w x.val

def alt : Weights := fun r => [19,18,19,3,3,6,6][r]?.getD 0

def altBin := bucket
  [36,39,42,45,48,51,54,55,58,61,67,73,74,76,77,79,80,92]
  [38,41,44,47,50,53,56,57,59,60,62,63,68,69,75,78,81,94]
  [9,12,15,18,21,24,27,28,31,34,37,40,46,49,52,65]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
theorem second_test : ∀ i : Model, ∀ b : Fin 66, ∀ n : Fin 6,
    (extra i b n).card ≤ 3 → altBin (points i b n alt) = some i := by decide +kernel

theorem read_alt {k : ℕ} (x : Case k) :
    altBin (report alt (full (2^(6*k+4))) - report alt x.val.2) = some (who x) := by
  obtain ⟨big,per⟩ := standard k
  obtain ⟨b,l,n,h,u,_,eq⟩ := transfer_score big per x.property
  rw [←eq alt,Nat.add_sub_cancel_left]
  exact second_test _ ⟨b,by omega⟩ ⟨n,by omega⟩ u

def preserves {T : Type} [DecidableEq T] (f : Letter → T) :=
  ∀ k, Decodes (fun _ : Case k => ()) who (fun x => bins f x.val.2)

theorem safe {T : Type} [Fintype T] [DecidableEq T] {f : Letter → T}
    (ok : refines f (palette longTable) ∨ refines f (palette alt)) : preserves f := by
  intro k
  apply (decodes_iff ..).mpr
  intro x y _ eq
  rcases ok with p|p
  · have e : report longTable x.val.2 = report longTable y.val.2 := transfer_bins eq _ p
    apply (decodes_iff ..).mp (no_length k 26 (by decide)) x y rfl
    simp only [residue,signed,e,same_size eq]
  have e : report alt x.val.2 = report alt y.val.2 := transfer_bins eq _ p
  have a := read_alt x
  rw [e] at a
  exact Option.some.inj (a.symm.trans (read_alt y))

end SevenCounters
