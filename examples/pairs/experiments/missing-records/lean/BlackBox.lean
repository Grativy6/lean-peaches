import Route
namespace Suite
open Trust Warning

-- A user receives only responses, not the machine's numbering of its states.
def linked (n : Nat) (L : Machine) (q u : Nat) :=
  (q=L.start ∧ u=0) ∨ ∃ x y, x<n ∧ y<n ∧ q=loc L x y ∧ u=slot n x y

variable {n x y z q u : Nat} {L : Machine} {p : Policy} {S : Plan}
theorem next (ok : rules n L p) (links : linked n L q u) (hz : z<n) :
    L.charge q z=(listener n p).charge u z ∧
      linked n L (L.next q z) ((listener n p).next u z) := by
  rcases links with ⟨rfl,rfl⟩|⟨x,y,hx,hy,rfl,rfl⟩
  · obtain ⟨mark,first⟩ := ok.1 z hz
    refine ⟨?_,Or.inr ⟨z,z,hz,hz,first,rfl⟩⟩
    change L.charge L.start z=true
    unfold Trust.mark at mark
    cases e:L.charge L.start z <;> simp [e] at mark ⊢
  · obtain ⟨answer,step⟩ := ok.2 x y z hx hy hz
    constructor
    · apply Bool.eq_iff_iff.mpr
      rw [table hx hy]
      unfold mark at answer
      cases e:L.charge (loc L x y) z <;> simp [e] at answer ⊢ <;> omega
    · rw [step,turn hx hy]
      split
      · exact Or.inr ⟨x,y,hx,hy,rfl,rfl⟩
      · exact Or.inr ⟨y,z,hy,hz,rfl,rfl⟩

theorem followsTable (ok : rules n L p) (links : linked n L q u)
    (l : List Nat) (v : valid n l) :
    transcript L l q=transcript (listener n p) l u := by
  induction l generalizing q u with
  | nil => rfl
  | cons z l ih =>
    obtain ⟨answer,more⟩ := next ok links (v z (by simp))
    rw [transcript,transcript,answer,ih more (fun i hi => v _ (List.mem_cons_of_mem _ hi))]

theorem atInput (ok : rules n L p) (h : List Nat) (v : valid n h) (hz : z<n) :
    L.charge (after L h) z=(listener n p).charge (after (listener n p) h) z := by
  have links : linked n L (after L h) (after (listener n p) h) := by
    induction h with
    | nil => exact Or.inl ⟨rfl,rfl⟩
    | cons i t ih =>
      have smaller := ih fun j mem => v _ (List.mem_cons_of_mem _ mem)
      exact (next ok smaller (v i (by simp))).2
  exact (next ok links hz).1

def member (n : Nat) (L : Machine) :=
  bounded n (1+n*n) L ∧ Trust.correct n false L
def passes (n : Nat) (S : Plan) (L : Machine) :=
  ∀ e∈S, transcript L (e.1::e.2) L.start=log n keepAll e
def sound (n : Nat) (S : Plan) :=
  ∀ L, member n L → passes n S L → Trust.correct n true L

theorem unnamed (many : 5≤n) (input : ready n S) :
    sound n S ↔ covers n S := by
  obtain ⟨_,detection⟩ := complete S input
  constructor
  · intro sure
    apply detection.mp
    intro f observations
    have original : member n (listener n f) :=
      ⟨fitMachine f (Nat.le_refl _),correctListener (by intro e;contradiction)⟩
    have new := sure _ original (fun s hs => observations s hs)
    exact (allowedChoices _ _ _).mp new rfl
  · intro cover M base seen
    have shape := (classify base.2 base.1 many).2.2
    have eq : sameLog n S (choice M) keepAll := by
      intro s hs
      obtain ⟨first,rest⟩ := input s hs
      have link : linked n M M.start 0 := Or.inl ⟨rfl,rfl⟩
      exact (followsTable shape link _ (valid_cons first rest)).symm.trans (seen _ hs)
    have canonical : Trust.correct n true (listener n (choice M)) :=
      (allowedChoices _ _ _).mpr (fun _ => detection.mpr cover _ eq)
    intro h v valid i hi legal
    rw [atInput shape h v hi]
    exact canonical _ v valid _ hi legal

-- Any response-only tester must pass the all-keep listener. Its path on
-- that machine cannot depend on differences outside the replies it received.
def testedEnough (n : Nat) (S : Plan) (verdict : Machine → Bool) :=
  verdict (listener n keepAll)=true ∧
  (∀ L, member n L → passes n S L → verdict L=verdict (listener n keepAll)) ∧
  (∀ L, member n L → verdict L=true → Trust.correct n true L)

theorem acceptingPath (many : 5≤n) (ok : permitted n S) {verdict : Machine → Bool}
    (honest : testedEnough n S verdict) : needed n≤S.length ∧ bill n≤total S := by
  have soundness : sound n S := by
    intro L mem passes'
    exact honest.2.2 _ mem ((honest.2.1 _ mem passes').trans honest.1)
  have cover := (unnamed many (available ok)).mp soundness
  have p := lower (by omega : 2≤n) ok cover
  exact ⟨p.1,p.2.2⟩
end Suite
