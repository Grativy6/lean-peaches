import SwappedEnds
import RunExamples

noncomputable section
namespace Different
open Stripes Stripes.Run Stripes.Frequency Stripes.Reflection Stripes.Lifted Fold
variable {x y a b c u v d : Nat}

/- The equality of the readings can outlive the symmetry used to infer it. -/
def viewAt (x d : Nat) := (Seed x 10 d ↔ d=7) ∧
  Fold.lossAt 10 d x=0 ∧ (Fold.right 10 d x=3 ↔ d=7)

theorem all_views (m : x%128=78 ∨ x%128=59) (h : 4≤d) : viewAt x d := by
  have s : Shape 10 4 3 := by constructor <;> decide
  have fits : 10<2^d := lt_of_lt_of_le (by decide : 10<2^4) (Nat.pow_le_pow_right (by decide) h)
  suffices Seed x 10 d ↔ d=7 by
    have drop : Fold.lossAt 10 d x=0 := by
      unfold Fold.lossAt
      rcases m with e|e
      · rw [(ten_even (show x%2=0 by omega)).2.2 d fits]
        simp [e]
      · rw [(ten_odd (show x%2=1 by omega)).2.2 d fits]
        simp [e]
    exact ⟨this,drop,by
      unfold Fold.right
      rw [Stripes.Reflection.right_three s fits,this]
      exact ⟨fun t => t.1,fun e => ⟨e,drop⟩⟩⟩
  rcases m with e|e
  · rw [(ten_even (show x%2=0 by omega)).1 d];omega
  · rw [(ten_odd (show x%2=1 by omega)).1 d];omega

theorem codes (xok : code a 0 x) (yok : code b 1 y) (h : 4≤d) :
    viewAt x d ∧ viewAt y d := by
  have lo : x%2^7=start a 0%2^7 := by
    rw [← xok.2,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 7≤19))]
  have ro : y%2^7=start b 1%2^7 := by
    rw [← yok.2,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 7≤19))]
  constructor
  · apply all_views _ h
    left
    change x%2^7=78
    rw [lo]
    rcases xok.1 with rfl|rfl|rfl <;> decide
  · apply all_views _ h
    right
    change y%2^7=59
    rw [ro]
    rcases yok.1 with rfl|rfl|rfl <;> decide

def sameReadings (x y d : Nat) := (Seed x 10 d ↔ Seed y 10 d) ∧
  Fold.lossAt 10 d x=Fold.lossAt 10 d y ∧ (Fold.right 10 d x=3 ↔ Fold.right 10 d y=3)

theorem matched (v1 : viewAt x d) (v2 : viewAt y d) : sameReadings x y d :=
  ⟨v1.1.trans v2.1.symm,v1.2.1.trans v2.2.1.symm,v1.2.2.trans v2.2.2.symm⟩

def safe (u v : Nat) := ∀ x y : Nat, x%2^u=78%2^u → y%2^v=59%2^v →
  ∀ d, 4≤d → sameReadings x y d

theorem report_price : safe u v ↔ 7≤u ∧ 7≤v := by
  constructor
  · intro ok
    constructor
    · by_contra! miss
      have ex := (ok 14 59 (trim (by decide : (14:Nat)%2^6=78%2^6) (by omega)) rfl 7 (by decide)).2.1
      unfold Fold.lossAt at ex
      rw [(ten_even (by decide : 14%2=0)).2.2 7 (by decide),
        (ten_odd (by decide : 59%2=1)).2.2 7 (by decide)] at ex
      norm_num at ex
    · by_contra! miss
      have ex := (ok 78 123 rfl (trim (by decide : (123:Nat)%2^6=59%2^6) (by omega)) 7 (by decide)).2.1
      unfold Fold.lossAt at ex
      rw [(ten_even (by decide : 78%2=0)).2.2 7 (by decide),
        (ten_odd (by decide : 123%2=1)).2.2 7 (by decide)] at ex
      norm_num at ex
  · rintro ⟨p,q⟩ i j ix jy e h
    exact matched (all_views (Or.inl (trim ix p)) h) (all_views (Or.inr (trim jy q)) h)

def decodes (u v : Nat) := ∀ a b c e : Nat, family a → family b → family c → family e →
  start a 0%2^u=start c 0%2^u → start b 1%2^v=start e 1%2^v → last a b=last c e

theorem even_read (p : family a) (q : family c)
    (e : start a 0%2^10=start c 0%2^10) : a=c := by
  rcases p with rfl|rfl|rfl <;> rcases q with rfl|rfl|rfl <;> first | rfl | norm_num [start] at e

theorem odd_read {e : Nat} (p : family b) (q : family e)
    (w : start b 1%2^8=start e 1%2^8) : b=394 ↔ e=394 := by
  rcases p with rfl|rfl|rfl <;> rcases q with rfl|rfl|rfl <;> first | decide | norm_num [start] at w

theorem prefix_price : decodes u v ↔ 10≤u ∧ 8≤v := by
  have a : family 138 := Or.inl rfl
  have b : family 394 := Or.inr (Or.inl rfl)
  have c : family 650 := Or.inr (Or.inr rfl)
  constructor
  · intro ok
    constructor
    · by_contra! miss
      have eq := ok _ _ _ _ a b c b
        (trim (by decide : start 138 0%2^9=start 650 0%2^9) (by omega)) rfl
      exact (by decide : last 138 394≠last 650 394) eq
    · by_contra! miss
      have eq := ok _ _ _ _ a a a b rfl
        (trim (by decide : start 138 1%2^7=start 394 1%2^7) (by omega))
      exact (by decide : last 138 138≠last 138 394) eq
  · rintro ⟨p,q⟩ i j r s fi fj fr fs eq same
    have ix := even_read fi fr (trim eq p)
    have jy := odd_read fj fs (trim same q)
    unfold last
    split_ifs <;> omega

theorem agreement_after (xok : code a 0 x) (yok : code b 1 y) (high : 10<d) :
    sameReadings x y d ∧ ¬∃ A, compatible A d x y := by
  obtain ⟨i,j⟩ := codes xok yok (by omega : 4≤d)
  refine ⟨matched i j,?_⟩
  rintro ⟨A,h⟩
  exact (not_le_of_gt high) (((window xok yok).mp h).2.2.trans (limits _ _).2)

end Different
