import TheSameDraw

namespace DrawBatches
open TheSameDraw

/-- With the same threshold for the entire experiment, the answers to
    one batch are ordered by inclusion, even if the probes are unordered. -/
def output (ds : List Nat) (p : Nat) := ds.map (pick p)
def votes (ds : List Nat) (p : Nat) := (ds.filter (pick p)).length

def gap (ds : List Nat) (p q : Nat) := ∀ d∈ds, pick p d=pick q d

theorem same_output (ds : List Nat) (p q : Nat) :
    output ds p=output ds q ↔ gap ds p q := by
  induction ds with
  | nil => simp [output,gap]
  | cons d ds ih =>
    change (pick p d :: output ds p=pick q d :: output ds q) ↔ _
    rw [List.cons.injEq,ih]
    simp [gap]

theorem votes_le (ds : List Nat) (p : Nat) : votes ds p≤ds.length :=
  List.length_filter_le _ _

theorem ordered (ds : List Nat) {p q : Nat} (lo : p≤q) :
    votes ds p≤votes ds q ∧
    (votes ds p=votes ds q ↔ output ds p=output ds q) := by
  induction ds with
  | nil => simp [votes,output]
  | cons d ds ih =>
    have h := ih.1
    by_cases a : d < p
    · have b : d < q := by omega
      have left : pick p d=true := by simp [pick,a]
      have right : pick q d=true := by simp [pick,b]
      simpa [votes,output,left,right] using ih
    by_cases b : d < q
    · have left : pick p d=false := by simp [pick,a]
      have right : pick q d=true := by simp [pick,b]
      simp [votes,output,left,right] at h ⊢
      omega
    · have left : pick p d=false := by simp [pick,a]
      have right : pick q d=false := by simp [pick,b]
      simp [votes,output,left,right] at ih ⊢
      exact ih

theorem count_suffices (ds : List Nat) (p q : Nat) :
    votes ds p=votes ds q ↔ output ds p=output ds q := by
  rcases Nat.le_total p q with h|h
  · exact (ordered ds h).2
  · rw [eq_comm (a:=votes ds p),eq_comm (a:=output ds p)]
    exact (ordered ds h).2

theorem legal_match {ds : List Nat} {N : Nat} (valid : ∀ d∈ds, d < N) (p q : Nat) :
    output ds p=output ds q ↔ MatchOn N (fun d => d∈ds) p q := by
  rw [same_output]
  exact ⟨fun h d _ mem => h d mem,fun h d mem => h d (valid d mem) mem⟩

def capacity : List Nat → Nat
  | [] => 1
  | b::later => (b+1)*capacity later

theorem positive (bs : List Nat) : 0<capacity bs := by
  induction bs with
  | nil => decide
  | cons b bs ih => exact Nat.mul_pos (Nat.succ_pos _) ih

-- Batches may be chosen after earlier answers. Repetitions are allowed.
-- The property below asks for an exact reader on the current live set.
def Solves (N : Nat) : List Nat → (Nat → Prop) → Prop
  | [], live => ∀ p q, live p → live q → p=q
  | b::later, live =>
    ∃ ds : List Nat, ds.length≤b ∧ (∀ d∈ds, d < N) ∧
      ∀ p, live p → Solves N later (fun q => live q ∧ output ds q=output ds p)

def Universal (N : Nat) (bs : List Nat) := Solves N bs (fun i => i≤N)

end DrawBatches
