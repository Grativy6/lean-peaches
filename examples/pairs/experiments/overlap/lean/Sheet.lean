import Descent
namespace Logbook
open Sections

-- A row (i,j,l,u) measures switches i through j-1.
abbrev Report := List (Nat × Nat × Nat × Nat)
def located (n : Nat) (r : Report) :=
  ∀ i j l u, (i,j,l,u)∈r → i≤j ∧ j≤n
def fits (r : Report) (w : Setting) :=
  ∀ i j l u, (i,j,l,u)∈r → l≤tally i j w ∧ tally i j w≤u

def links : Nat → Graph
  | 0 => []
  | i+1 => (i,i+1,1,0)::(i+1,i,0,0)::links i
def fromRows : Report → Graph
  | [] => []
  | (i,j,l,u)::t => (i,j,u,0)::(j,i,0,l)::fromRows t
def graph (n : Nat) (r : Report) := links n ++ fromRows r

variable {n k i j p q : Nat} {e : Graph} {w : Setting} {r : Report} {h : Label}

theorem inLinks (less : i<n) :
    (i,i+1,1,0)∈links n ∧ (i+1,i,0,0)∈links n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases a : i=n
    · subst i;simp [links]
    obtain ⟨l,r⟩ := ih (by omega)
    simp [links,l,r]

theorem safeLinks (n : Nat) : legal n (links n) := by
  induction n with
  | zero => intro _ _ _ _ h;contradiction
  | succ n ih =>
    intro i j p q hit
    rw [links,List.mem_cons,List.mem_cons] at hit
    rcases hit with x|x|x
    · cases x;omega
    · cases x;omega
    · have := ih _ _ _ _ x;omega

theorem safeGraph (whereAt : located n r) : legal n (graph n r) := by
  suffices legal n (fromRows r) by
    intro i j p q h
    rcases List.mem_append.mp h with hit|hit
    · exact safeLinks n _ _ _ _ hit
    · exact this _ _ _ _ hit
  induction r with
  | nil => intro _ _ _ _ h;contradiction
  | cons a r ih =>
    obtain ⟨x,y,l,u⟩ := a
    have := whereAt x y l u (by simp)
    intro i j p q hit
    rw [fromRows,List.mem_cons,List.mem_cons] at hit
    rcases hit with z|z|z
    · cases z;omega
    · cases z;omega
    · exact ih (fun _ _ _ _ m => whereAt _ _ _ _ (List.mem_cons_of_mem _ m)) _ _ _ _ z

theorem forward (r : Report) (hi : i≤n) : Route (graph n r) 0 i i 0 := by
  induction i with
  | zero => exact .here
  | succ i ih =>
    exact .add (ih (by omega)) (List.mem_append.mpr (Or.inl (inLinks hi).1))

theorem backward (r : Report) (hi : i≤n) : Route (graph n r) i 0 0 0 := by
  induction i with
  | zero => exact .here
  | succ i ih =>
    have step : Route (graph n r) (i+1) i (0+0) (0+0) :=
      .add .here (List.mem_append.mpr (Or.inl (inLinks hi).2))
    exact join step (ih (by omega))

theorem bothSearches (ok : located n r) :
    impossible (graph n r) ∨
      ∃ a b, optimal n (graph n r) a ∧ optimal n (rev (graph n r)) b := by
  have inBound := safeGraph ok
  have out : home n (graph n r) := fun _ hi => ⟨_,_,backward r hi,by omega⟩
  have back : home n (rev (graph n r)) :=
    fun _ hi => ⟨_,_,reverseRoute (forward r hi),by omega⟩
  have upper : exactAt n (graph n r) (fun j => n+j) :=
    fun _ hi => ⟨_,_,forward r hi,rfl⟩
  have lower : exactAt n (rev (graph n r)) (fun _ => n) :=
    fun _ hi => ⟨_,_,reverseRoute (backward r hi),rfl⟩
  rcases solve inBound out upper (by simp) with loop|⟨a,x⟩
  · exact Or.inl loop
  rcases solve (legalRev inBound) back lower (by simp) with bad|⟨b,y⟩
  · exact Or.inl (returnBad bad)
  · exact Or.inr ⟨a,b,x,y⟩

theorem combine (e d : Graph) (h : Label) :
    respects (e++d) h ↔ respects e h ∧ respects d h := by
  constructor
  · intro p
    exact ⟨fun _ _ _ _ m => p _ _ _ _ (List.mem_append.mpr (Or.inl m)),
      fun _ _ _ _ m => p _ _ _ _ (List.mem_append.mpr (Or.inr m))⟩
  · rintro ⟨x,y⟩ i j a b z
    rcases List.mem_append.mp z with m|m
    · exact x _ _ _ _ m
    · exact y _ _ _ _ m

theorem readLinks (n : Nat) (w : Setting) : respects (links n) (before w) := by
  induction n with
  | zero => intro _ _ _ _ h;contradiction
  | succ n ih =>
    have step : before w n≤before w (n+1) ∧ before w (n+1)≤before w n+1 := by
      simp only [before,num];split <;> omega
    intro i j p q hit
    rw [links,List.mem_cons,List.mem_cons] at hit
    rcases hit with z|z|z
    · cases z;omega
    · cases z;omega
    · exact ih _ _ _ _ z

theorem precise (ok : located n r) (w : Setting) :
    fits r w ↔ respects (graph n r) (before w) := by
  rw [graph,combine,and_iff_right (readLinks n w)]
  induction r with
  | nil =>
    constructor <;> intro _ _ _ _ _ m <;> contradiction
  | cons a r ih =>
    obtain ⟨i,j,l,u⟩ := a
    have ij := (ok i j l u (by simp)).1
    have small : located n r := fun _ _ _ _ h => ok _ _ _ _ (List.mem_cons_of_mem _ h)
    have part := ih small
    have eq : tally i j w=before w j-before w i := by
      rw [tally,Nat.min_eq_left ij,Nat.max_eq_right ij]
    have bound := (span w i j ij).1
    constructor
    · intro valid
      have limit := valid i j l u (by simp)
      have old := part.mp (fun _ _ _ _ h => valid _ _ _ _ (List.mem_cons_of_mem _ h))
      intro x y p q hit
      rw [fromRows,List.mem_cons,List.mem_cons] at hit
      rcases hit with z|z|z
      · cases z;omega
      · cases z;omega
      · exact old _ _ _ _ z
    · intro valid
      rw [fromRows] at valid
      have hi := valid i j u 0 (by simp)
      have lo := valid j i 0 l (by simp)
      have old := part.mpr (fun _ _ _ _ h =>
        valid _ _ _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
      intro x y a b hit
      rcases List.mem_cons.mp hit with z|z
      · cases z;omega
      · exact old _ _ _ _ z
end Logbook
