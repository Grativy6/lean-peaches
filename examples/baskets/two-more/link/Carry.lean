import PictureDay
import TwoMore

open RunNames LineItems

def CarryLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b => iffP
  (TwoMore.Occurs (successor n) a b zero)
  (both (PictureDay.Possible n a b) (eqN (b (successor (successor n))) zero)))))

theorem row_before (n : Nat) (s : View) (i : Nat) (h : i≤n) :
    TwoMore.Pad (n+1) s i=s i := by
  have q : i ≠ n+1 := by omega
  simp [TwoMore.Pad,choose,sameN,q]

theorem row_end (n : Nat) (s : View) : TwoMore.Pad n s n=0 := by
  simp [TwoMore.Pad,zero,choose,sameN]

theorem sum_empty (n : Nat) (f : View) :
    TwoMore.accMass f n=0 ↔ ∀ i,i<n → f i=0 := by
  induction n with
  | zero => simp [TwoMore.accMass]
  | succ n ih =>
    rw [TwoMore.accMass]
    constructor
    · intro h i hi
      by_cases t : i=n
      · rw [t];omega
      · exact ih.mp (by omega) i (by omega)
    · intro w
      have a := w n (by omega)
      have b := ih.mpr (fun i hi => w i (by omega))
      omega

theorem carry_law : CarryLaw := by
  intro n a b
  constructor
  · rintro ⟨f,⟨s,t,h⟩,q⟩
    unfold TwoMore.Amount eqN successor zero at q
    have z (i) (hi : i≤n+1) : f i=0 := (sum_empty _ _).mp q i (by omega)
    unfold TwoMore.Ledger allN both eqN leN ltN implies successor zero addN at h
    unfold both eqN successor zero
    refine ⟨⟨s,t,?_,h.2.2.1,?_,?_⟩,by rw [h.2.2.2.2,z (n+1) (Nat.le_refl _)]⟩
    · intro i hi
      unfold leN at hi
      have l := h.2.1 i (by omega)
      rw [row_before _ _ _ hi,z (i+1) (by omega)] at l
      exact l
    · intro i hi
      unfold ltN at hi
      have w := h.2.2.2.1 i (by omega)
      rw [z i (by omega)] at w
      unfold eqN successor addN
      omega
    · have w := h.2.2.2.1 n (by omega)
      have last := h.2.1 (n+1) (Nat.le_refl _)
      rw [row_end] at last
      rw [z n (by omega)] at w
      unfold eqN successor
      omega
  · rintro ⟨⟨s,t,h⟩,endBin⟩
    unfold PictureDay.Panel allN both implies eqN leN ltN addN successor zero at h
    refine ⟨fun _ => 0,⟨TwoMore.Pad (n+1) s,TwoMore.Pad (n+1) t,?_⟩,?_⟩
    · unfold TwoMore.Ledger both allN implies leN ltN eqN zero successor addN
      refine ⟨rfl,?_,?_,?_,endBin⟩
      · intro i hi
        by_cases e : i=n+1
        · subst i;rw [row_end,row_end,row_end]; rfl
        · simp only [row_before n _ i (by omega),Nat.add_zero]
          exact h.1 _ (by omega)
      · rw [row_before n s 0 (by omega)]
        exact h.2.1
      · intro i hi
        simp only [row_before n t i (by omega),Nat.add_zero]
        by_cases e : i=n
        · subst i;rw [row_end];omega
        · rw [row_before n s (i+1) (by omega)]
          have step := h.2.2.1 i (by omega)
          omega
    · exact (sum_empty _ _).mpr (fun _ _ => rfl)
