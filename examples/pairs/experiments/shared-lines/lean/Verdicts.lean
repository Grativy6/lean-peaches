import Between
namespace Logbook
open Sections DeskRoutes

def consistent (r : Report) := ∃ w, fits r w
def fixedEnd (n : Nat) (r : Report) :=
  consistent r ∧ ∀ v w, fits r v → fits r w → track v n=track w n
def mixedEnd (n : Nat) (r : Report) :=
  ∃ v w, fits r v ∧ fits r w ∧ track v n≠track w n
def oneLine (n : Nat) (r : Report) :=
  consistent r ∧ ∀ v w, fits r v → fits r w → ∀ i, i<n → v i=w i
def sameCuts (n : Nat) (a b : Setting) := ∀ i, i≤n → before a i=before b i
def permits (n : Nat) (r : Report) :=
  consistent r ∧ ∀ w, fits r w →
    DeskRoutes.clean DeskRoutes.Port (DeskRoutes.add DeskRoutes.Port (rail n w) (top n) entry)
def blocked (n : Nat) (r : Report) :=
  consistent r ∧ ∀ w, fits r w → ReturnRail n w

variable {n : Nat} {r : Report} {a b v w : Setting}

theorem sameEnd (h : before v n=before w n) : track v n=track w n := by
  have eq : num (track v n)=num (track w n) := by rw [←parity,←parity,h]
  cases u:track v n <;> cases t:track w n <;> simp [u,t,num] at eq ⊢

theorem adjacent (d : before v n+1=before w n) : track v n≠track w n := by
  intro h
  have one := parity v n;have two := parity w n
  rw [h] at one;omega

theorem mixed (ok : located n r) (ticket : capTicket n r a b) :
    mixedEnd n r ↔ before a n<before b n := by
  constructor
  · rintro ⟨v,w,x,y,ne⟩
    have l := (finalRange ok ticket _).mp ⟨v,x,rfl⟩
    have u := (finalRange ok ticket _).mp ⟨w,y,rfl⟩
    apply Nat.lt_of_not_ge;intro hi;exact ne (sameEnd (by omega))
  · intro lo
    obtain ⟨u,h,p⟩ := (finalRange ok ticket (before a n+1)).mpr (by omega)
    exact ⟨a,u,ticket.1,h,adjacent p.symm⟩

theorem fixed (ok : located n r) (ticket : capTicket n r a b) :
    fixedEnd n r ↔ before a n=before b n := by
  constructor
  · rintro ⟨_,always⟩
    have low := (finalRange ok ticket _).mp ⟨a,ticket.1,rfl⟩
    have close : ¬before a n<before b n := by
      intro gap;obtain ⟨v,w,x,y,ne⟩ := (mixed ok ticket).mpr gap
      exact ne (always v w x y)
    omega
  · intro eq
    refine ⟨⟨a,ticket.1⟩,fun v w x y => ?_⟩
    have l := (finalRange ok ticket _).mp ⟨v,x,rfl⟩
    have u := (finalRange ok ticket _).mp ⟨w,y,rfl⟩
    exact sameEnd (by omega)

theorem sameSwitches : sameCuts n a b ↔ ∀ i, i<n → a i=b i := by
  constructor
  · intro h i hi
    have x := h i (by omega)
    have y := h (i+1) hi
    rw [before,before,x,Nat.add_left_cancel_iff] at y
    cases u:a i <;> cases v:b i <;> simp [num,u,v] at y ⊢
  · intro h i hi
    induction i with
    | zero => rfl
    | succ i ih => rw [before,before,ih (by omega),h i hi]

theorem unique (ok : located n r) (proof : certificate n r a b) :
    oneLine n r ↔ sameCuts n a b := by
  constructor
  · rintro ⟨_,h⟩;exact sameSwitches.mpr (h _ _ proof.1.1 proof.2.1)
  · intro eq;refine ⟨⟨_,proof.1.1⟩,fun v w x y => sameSwitches.mp ?_⟩
    intro i hi
    have f := pinned ok proof x hi
    have g := pinned ok proof y hi
    have := eq i hi;omega

theorem oldQuestion (ok : located n r) (ticket : capTicket n r a b) :
    (permits n r ↔ before a n=before b n ∧ track a n=true) ∧
    (blocked n r ↔ before a n=before b n ∧ track a n=false) := by
  have uniqueBit : ∀ bit, (∀ w, fits r w → track w n=bit) ↔
      before a n=before b n ∧ track a n=bit := by
    intro bit;constructor
    · intro h
      have constant : fixedEnd n r :=
        ⟨⟨_,ticket.1⟩,fun v w x y => (h _ x).trans (h _ y).symm⟩
      exact ⟨(fixed ok ticket).mp constant,h _ ticket.1⟩
    · rintro ⟨eq,hit⟩ w h
      exact (((fixed ok ticket).mpr eq).2 _ _ h ticket.1).trans hit
  have live : consistent r := ⟨_,ticket.1⟩
  have darkEnd : ∀ w, ReturnRail n w ↔ track w n=false := fun w => (rail_law n w).2
  simp only [permits,blocked,live,true_and,inserted,darkEnd,uniqueBit]

theorem exhaustive (ok : located n r) :
    impossible (graph n r) ∨ permits n r ∨ blocked n r ∨ mixedEnd n r := by
  rcases inspect ok with bad|⟨x,y,proof⟩
  · exact Or.inl bad
  have t := reduce proof
  have cap := pinned ok proof proof.1.1 (Nat.le_refl n)
  by_cases e : before x n<before y n
  · exact Or.inr (Or.inr (Or.inr ((mixed ok t).mpr e)))
  cases p:track x n with
  | true => exact Or.inr (Or.inl ((oldQuestion ok t).1.mpr ⟨by omega,p⟩))
  | false => exact Or.inr (Or.inr (Or.inl ((oldQuestion ok t).2.mpr ⟨by omega,p⟩)))
end Logbook
