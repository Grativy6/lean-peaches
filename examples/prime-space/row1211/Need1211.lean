import Row1211

/-! A prime required from several panels need not be individually forced.
This version also conditions on retaining an already issued name. -/
namespace PrimeWorkshop.Pairing
open Finset Growth
abbrev Roster := Finset ℕ
abbrev Probes := List (List ℕ)

def missing (k : ℕ) (S : Roster) (P : Probes) :=
  P ≠ [] ∧ ∀ I ∈ P, legal 1211 k I ∧ panel 1211 I ≠ 1 ∧ ∀ p ∈ S, ¬p ∣ panel 1211 I

def joint (P : Probes) := FourColumns.joint 0 (P.map (panel 1211))

variable {D S : Roster} {P : Probes} {k : ℕ}

theorem compulsory {W : List Witness} (ok : serves 1211 k D)
    (verified : ∀ w ∈ W, genuine 1211 k w)
    (every : ∀ p ∈ S, ∃ w ∈ W, w.2 = [p]) : S ⊆ D := by
  intro p hp
  obtain ⟨w,m,e⟩ := every _ hp
  obtain ⟨q,hq,h⟩ := necessary ok verified w m
  rw [e,List.mem_singleton] at hq
  exact hq ▸ h

/-- The same extra prime must serve all these panels if there is only one slot left. -/
theorem extra (ok : serves 1211 k D) (sub : S ⊆ D) (h : missing k S P) :
    S.card+1 ≤ D.card ∧
    (D.card ≤ S.card+1 → ∃ p ∈ D, p.Prime ∧ p ∣ joint P) := by
  have step (I) (hi : I ∈ P) : ∃ p ∈ D \ S, p.Prime ∧ p ∣ panel 1211 I := by
    obtain ⟨leg,ne,out⟩ := h.2 I hi
    obtain ⟨p,mem,pr,dv⟩ := ok I leg ne
    exact ⟨p,mem_sdiff.mpr ⟨mem,fun a => out p a dv⟩,pr,dv⟩
  obtain ⟨I,hi⟩ := List.exists_mem_of_ne_nil P h.1
  obtain ⟨p,m,pr,_⟩ := step _ hi
  have cnt := card_sdiff_add_card_eq_card sub
  have pos := card_pos.mpr (show (D \ S).Nonempty from ⟨p,m⟩)
  refine ⟨by omega, fun low => ⟨p,(mem_sdiff.mp m).1,pr,?_⟩⟩
  apply (FourColumns.divisor ..).mpr
  refine ⟨Nat.dvd_zero _,?_⟩
  intro d hd
  obtain ⟨J,mem,rfl⟩ := List.mem_map.mp hd
  obtain ⟨q,mq,_,dv⟩ := step J mem
  have eq := card_le_one_iff.mp (show (D \ S).card ≤ 1 by omega) m mq
  rwa [eq]

theorem single (ok : serves 1211 k D) (sub : S ⊆ D) (h : missing k S P)
    (low : D.card ≤ S.card+1) {p : ℕ} (pr : p.Prime) (e : joint P = p) : p ∈ D := by
  obtain ⟨q,m,prime,d⟩ := (extra ok sub h).2 low
  rw [e] at d
  exact (pr.dvd_iff_eq prime.ne_one).mp d ▸ m

theorem two (ok : serves 1211 k D) (sub : S ⊆ D) (h : missing k S P) (e : joint P=1) :
    S.card+2 ≤ D.card := by
  by_contra! small
  obtain ⟨p,_,pr,d⟩ := (extra ok sub h).2 (by omega)
  exact pr.not_dvd_one (e ▸ d)

set_option maxRecDepth 24000
set_option maxHeartbeats 18000000

def base2 : Roster := {7,173}
def forced2 : List Witness := [([519,1],[7]),
  ([525,1],[173])]
def tests2 : Probes := [[346,7],[346,35],[519,406],[519,126],[519,154],[519,364],[519,455],[519,427]]

theorem need2 (ok : serves 1211 2 D) : base2 ⊆ D := by
  apply compulsory (W:=forced2) ok
  · unfold genuine legal PrimeRoutes.valid
    decide +kernel
  decide +kernel

theorem floor2 (ok : serves 1211 2 D) : 3 ≤ D.card := by
  have h : missing 2 base2 tests2 := by unfold missing legal; decide +kernel
  have lower := (extra ok (need2 ok) h).1
  rwa [show base2.card+1 = 3 by decide +kernel] at lower

def base3 : Roster := {5,7,11,173}
def forced3 : List Witness := [([519,364,2],[5]),
  ([519,1],[7]),
  ([519,525,2],[11]),
  ([525,1],[173])]
def tests3 : Probes := [[519,364,5],[605,346,35],[605,519,126],[605,519,406],[519,364,10],[519,243,35],[519,364,51],[519,364,136],[519,186,364],[519,501,364],[519,485,126],[519,455,364],[519,485,455]]

theorem need3 (ok : serves 1211 3 D) : base3 ⊆ D := by
  apply compulsory (W:=forced3) ok
  · unfold genuine legal PrimeRoutes.valid
    decide +kernel
  decide +kernel

theorem floor3 (ok : serves 1211 3 D) : 6 ≤ D.card := by
  have h : missing 3 base3 tests3 := by unfold missing legal; decide +kernel
  have lower := two ok (need3 ok) h (by decide +kernel)
  rwa [show base3.card+2 = 6 by decide +kernel] at lower

def base4 : Roster := {5,7,11,13,31,151,173}
def forced4 : List Witness := [([519,364,2],[5]),
  ([519,1],[7]),
  ([519,525,2],[11]),
  ([605,519,126,3],[13]),
  ([406,364,519,3],[31]),
  ([519,186,364,4],[151]),
  ([525,1],[173])]
def tests4 : Probes := [[605,519,186,364],[605,519,340,126],[455,217,519,364]]

theorem need4 (ok : serves 1211 4 D) : base4 ⊆ D := by
  apply compulsory (W:=forced4) ok
  · unfold genuine legal PrimeRoutes.valid
    decide +kernel
  decide +kernel

theorem floor4 (ok : serves 1211 4 D) : 8 ≤ D.card := by
  have h : missing 4 base4 tests4 := by unfold missing legal; decide +kernel
  have lower := (extra ok (need4 ok) h).1
  rwa [show base4.card+1 = 8 by decide +kernel] at lower

def base5 : Roster := {2,5,7,11,13,17,31,151,173}
def forced5 : List Witness := [([455,217,519,364,4],[2]),
  ([519,364,2],[5]),
  ([519,1],[7]),
  ([519,525,2],[11]),
  ([605,519,126,3],[13]),
  ([364,217,519,154,5],[17]),
  ([406,364,519,3],[31]),
  ([519,186,364,4],[151]),
  ([525,1],[173])]
def tests5 : Probes := [[605,519,340,155,7],[605,519,497,340,155],[519,340,485,186,455]]

theorem need5 (ok : serves 1211 5 D) : base5 ⊆ D := by
  apply compulsory (W:=forced5) ok
  · unfold genuine legal PrimeRoutes.valid
    decide +kernel
  decide +kernel

theorem floor5 (ok : serves 1211 5 D) : 11 ≤ D.card := by
  have h : missing 5 base5 tests5 := by unfold missing legal; decide +kernel
  have lower := two ok (need5 ok) h (by decide +kernel)
  rwa [show base5.card+2 = 11 by decide +kernel] at lower

def base6 : Roster := {2,3,5,7,11,13,17,31,67,71,151,173,241,401}
def forced6 : List Witness := [([455,217,519,364,4],[2]),
  ([605,519,497,340,186,6],[3]),
  ([519,364,2],[5]),
  ([519,1],[7]),
  ([519,525,2],[11]),
  ([605,519,126,3],[13]),
  ([364,217,519,154,5],[17]),
  ([406,364,519,3],[31]),
  ([364,304,217,519,19,6],[67]),
  ([605,519,340,485,155,7],[71]),
  ([519,186,364,4],[151]),
  ([525,1],[173]),
  ([605,406,340,217,519,10],[241]),
  ([455,340,243,217,519,9],[401])]
def tests6 : Probes := [[406,340,243,217,519,154]]

theorem need6 (ok : serves 1211 6 D) : base6 ⊆ D := by
  apply compulsory (W:=forced6) ok
  · unfold genuine legal PrimeRoutes.valid
    decide +kernel
  decide +kernel

theorem floor6 (ok : serves 1211 6 D) : 15 ≤ D.card := by
  have h : missing 6 base6 tests6 := by unfold missing legal; decide +kernel
  have lower := (extra ok (need6 ok) h).1
  rwa [show base6.card+1 = 15 by decide +kernel] at lower

def base7 : Roster := {2,3,5,7,11,13,17,31,67,71,151,173,241,401,601}
def forced7 : List Witness := [([455,217,519,364,4],[2]),
  ([605,519,497,340,186,6],[3]),
  ([519,364,2],[5]),
  ([519,1],[7]),
  ([519,525,2],[11]),
  ([605,519,126,3],[13]),
  ([364,217,519,154,5],[17]),
  ([406,364,519,3],[31]),
  ([364,304,217,519,19,6],[67]),
  ([605,519,340,485,155,7],[71]),
  ([519,186,364,4],[151]),
  ([525,1],[173]),
  ([605,406,340,217,519,10],[241]),
  ([455,340,243,217,519,9],[401]),
  ([519,404,340,485,217,154,10],[601])]
def tests7 : Probes := [[605,519,404,497,340,485,155]]

theorem need7 (ok : serves 1211 7 D) : base7 ⊆ D := by
  apply compulsory (W:=forced7) ok
  · unfold genuine legal PrimeRoutes.valid
    decide +kernel
  decide +kernel

theorem floor7 (ok : serves 1211 7 D) : 16 ≤ D.card := by
  have h : missing 7 base7 tests7 := by unfold missing legal; decide +kernel
  have lower := (extra ok (need7 ok) h).1
  rwa [show base7.card+1 = 16 by decide +kernel] at lower

theorem at_two (ok : serves 1211 2 D) (size : D.card=3) : 241 ∈ D := by
  apply single ok (need2 ok) (P:=tests2)
  · unfold missing legal; decide +kernel
  · rw [size];decide
  · decide
  decide +kernel

def extraSteps : Probes := [[519,364,5],[519,243,35],[519,485,126],[519,485,455]]

theorem at_three (ok : serves 1211 3 D) (size : D.card=6) (previous : 241 ∈ D) :
    71 ∈ D := by
  apply single ok (insert_subset previous (need3 ok)) (P:=extraSteps)
  · unfold missing legal;decide +kernel
  · rw [size];decide
  · decide
  decide +kernel

theorem at_four (ok : serves 1211 4 D) (a : 241 ∈ D) (b : 71 ∈ D) : 9 ≤ D.card := by
  have cap := card_le_card (insert_subset a (insert_subset b (need4 ok)))
  rwa [show (insert 241 (insert 71 base4)).card=9 by decide +kernel] at cap

#print axioms floor5
#print axioms floor6
#print axioms floor7
#print axioms at_two
#print axioms at_three
#print axioms at_four

end PrimeWorkshop.Pairing
