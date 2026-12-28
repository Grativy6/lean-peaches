import SixBits
import CallingOrder

namespace SealedQuestions
open Candidates Inspect LocalTalk SmallMessages QuestionSheets AskThePetals WhichQuartet CountPetals SixBits
set_option maxHeartbeats 40000000
set_option maxRecDepth 12288


-- No earlier answer enters a query. The only secret input to each test
-- is the record at its designated seat. The receiver knows the public pool.
def Works (u : Nat) (sheet : List Query) (read : List Bool → Code) :=
  ∀ team, Possible u none team → ∀ seats, seats.Perm team →
    read (replies sheet seats)=identify team
def Budget (u d : Nat) :=
  ∃ sheet : List Query, ∃ read : List Bool → Code, sheet.length≤d ∧ Works u sheet read

theorem works_law (u : Nat) : Works u (form u) (SixBits.decode u) := by
  intro team a xs p
  obtain ⟨i,g⟩ := AskThePetals.seating_law _ _ a
  exact SixBits.succeeds_law _ _ i _ (p.trans g)

theorem separates_law (u : Nat) (qs : List Query) (read : List Bool → Code)
    (h : Works u qs read) : Distinct u qs := by
  have key (t : Code) (i : t∈choices u none) (xs : List Nat) (p : xs.Perm (rows t)) :
      read (replies qs xs)=t := by
    have m := source_law _ _ _ i
    obtain ⟨j,e⟩ := read_law _ _ _ m
    have q := quartets_law.2.2.2.2 (identify (rows t)) t
      ((choices_law _ _ _).mp j).1 ((choices_law _ _ _).mp i).1 (fun x => (e x).symm)
    exact (h _ m _ p).trans q
  intro t s i j xs ys p q e
  exact (key _ i _ p).symm.trans ((congrArg read e).trans (key _ j _ q))

theorem exact_law (u d : Nat) (h : multiplicity u=5) : Budget u d ↔ 6≤d := by
  constructor
  · rintro ⟨qs,read,n,k⟩
    exact Nat.le_trans (QuestionSheets.lower_law u h qs (separates_law _ _ _ k)) n
  exact fun j => ⟨form u,SixBits.decode u,Nat.le_trans (SixBits.length_law u) j,SealedQuestions.works_law u⟩

theorem free_law (u : Nat) (h : multiplicity u=1) : Budget u 0 :=
  ⟨form u,SixBits.decode u,by rw [SixBits.free_law u h]; exact Nat.le_refl 0,SealedQuestions.works_law u⟩

theorem all_pools_law (d : Nat) : (∀ u,Budget u d) ↔ 6≤d := by
  constructor
  · intro h
    exact (SealedQuestions.exact_law 447 d (by decide +kernel)).mp (h 447)
  intro n u
  exact ⟨form u,SixBits.decode u,Nat.le_trans (SixBits.length_law u) n,SealedQuestions.works_law u⟩

theorem ladder_law (u d : Nat) (h : multiplicity u=5) :
    (WhichQuartet.Fits u none (2^d) ↔ 3≤d) ∧
    ((∃ p, Solves u p ∧ depth p ≤ d) ↔ 4≤d) ∧
    (CallingOrder.Fixed u d ↔ 5≤d) ∧ (Budget u d ↔ 6≤d) :=
  ⟨WhichQuartet.five_law u d h,AskThePetals.exact_law u d h,
    CallingOrder.exact_law u d h,SealedQuestions.exact_law u d h⟩
end SealedQuestions
