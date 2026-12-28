import Edges
namespace Orders
open Track Edges
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def descending (i : Nat) := (34-2*i)%17
def rev (s : Plan) (i : Nat) := s (16-1-(i-1)+1)
def backwards := rev descending
def shortest (i : Nat) := (17-i)%17

theorem original : plan descending=Direction.descending := by
  funext i
  apply Fin.ext
  change ((34-2*(i+1))%17)%17=(32-2*i)%17
  rw [Nat.mod_mod,show 34-2*(i+1)=32-2*i by omega]

theorem reverseOrder (s : Plan) : plan (rev s)=ReversePlan.rev (plan s) 16 := by
  funext i
  apply Fin.ext
  change s (16-1-(i+1-1)+1)%17=s (16-1-i+1)%17
  rw [Nat.add_sub_cancel]

theorem flip (N : Nat) :
    Turns.uses (plan descending) 16 = Turns.uses (plan backwards) 16 ∧
    (accepts descending N ↔ 529≤N) ∧ (accepts backwards N ↔ 321≤N) := by
  unfold accepts backwards
  rw [reverseOrder,original]
  exact Direction.flip N

theorem same_price {s v : Plan} (h : same s v) : price s=price v := by
  have g (i : Nat) (l : i≤16) : start s i=start v i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have c : plan s i=plan v i := by
        have r := h (i+1) l
        simp only [tag,Nat.add_one_ne_zero,ite_false] at r
        exact Fin.ext r
      change Shared.align (start s i+16) (plan s i)=Shared.align (start v i+16) (plan v i)
      rw [c,ih (by omega)]
  exact congrArg (·+17) (g 16 (by decide))

theorem transfer {s v w : Plan} {t : Nat} (T : neighbor t) (H : paired s v t)
    (E : same s w) : same v (swap w t) := by
  intro i I
  rw [swapped _ _ _ T]
  unfold neighbor at T
  by_cases e : i=t
  · subst i;rw [move,ite_eq_left rfl,← H.2.1,E _ (by omega)]
  by_cases f : i=t+1
  · subst i;rw [move,ite_eq_right e,ite_eq_left rfl,← H.1,E _ (by omega)]
  rw [move,ite_eq_right e,ite_eq_right f,←H.2.2 i I e f,E i I]

def check (s : Plan) := ∀ i j : Fin 17, i.val<j.val → tag s i.val≠tag s j.val

theorem checked {s : Plan} (h : check s) : valid s :=
  fun i j l h' => h ⟨i,by omega⟩ ⟨j,by omega⟩ l

theorem witness (t : Nat) (T : neighbor t) (M : ¬middle t) :
    valid (prototype t) ∧ high (prototype t) ∧ high (swap (prototype t) t) := by
  have test : ∀ a : Fin 16, 1≤a.val → a.val≠7 → a.val≠8 →
      (∀ i j : Fin 17, i.val<j.val → tag (prototype a.val) i.val ≠ tag (prototype a.val) j.val) ∧
      512<price (prototype a.val) ∧ 512<price (swap (prototype a.val) a.val) := by
    decide +kernel
  obtain ⟨v,x,y⟩ := test ⟨t,T.2⟩ T.1 (fun z => M (Or.inl z)) (fun z => M (Or.inr z))
  exact ⟨checked v,x,y⟩

theorem from_template {s v : Plan} {t : Nat} (T : neighbor t) (H : paired s v t)
    (N : ¬ middle t) (E : same s (prototype t)) : high s ∧ high v := by
  unfold high
  rw [same_price E,same_price (transfer T H E)]
  exact (witness t T N).2

theorem classification (s : Plan) (t : Nat) (V : valid s) (T : neighbor t) :
    high s ∧ high (swap s t) ↔
    ¬middle t ∧ (same s (prototype t) ∨ same (swap s t) (prototype t)) := by
  have H := exchange s t T
  constructor
  · rintro ⟨a,b⟩
    exact forced T H (path V a) (path (preserved T V) b)
  · rintro ⟨M,E|E⟩
    · exact from_template T H M E
    · exact (from_template T (reversed H) M E).symm

def reliable (t : Nat) := ∀ s, valid s → high s → accepts (swap s t) 512

theorem central (t : Nat) (T : neighbor t) : reliable t ↔ middle t := by
  constructor
  · intro works
    apply Classical.byContradiction
    intro N
    obtain ⟨V,H,B⟩ := witness t T N
    have fits := works _ V H
    exact Nat.not_le_of_lt B ((optimum _ _ (allowed (preserved T V))).mp fits)
  · intro h s V B
    apply (optimum _ _ (allowed (preserved T V))).mpr
    apply Nat.le_of_not_gt
    intro other
    exact ((classification _ _ V T).mp ⟨B,other⟩).1 h

theorem endpoints : valid descending ∧ valid backwards ∧ valid shortest ∧
    price descending=529 ∧ price backwards=321 ∧ price shortest=273 := by
  refine ⟨checked ?_,checked ?_,checked ?_,by decide +kernel⟩ <;> unfold check <;> decide +kernel

end Orders
