import SwapBits

/- A counting bound inside each individual clock cell.
   Bad parents inject into safe ones for a fixed penultimate bit.
   This holds before any weights are moved. -/
noncomputable section
namespace Partners
open GapWord Masks Actual OddPeriod SwapBits RingDistance Finset
variable {n : ℕ} {p q r : Word} {e : Bool}

def repeated (n : ℕ) (e : Bool) (p : Word) := bad (wrap n e p)

theorem safe (odd : (n+2)%2=1) (d : repeated n e p) (u : near n e p q) :
    ¬ repeated n e q := by
  obtain ⟨v,a,h⟩ := u
  have g : errors (wrap n e p) (wrap n e q) ⊆ {a,lastPos n} := by
    intro i m
    by_contra w
    rw [mem_insert,mem_singleton,not_or] at w
    exact miss.mp m (h _ w.1 w.2)
  intro t
  have l := apart odd d t (fun b => v (congrFun b _))
  have z := (card_le_card g).trans (card_le_two (a:=a) (b:=lastPos n))
  exact Nat.not_le_of_gt (show 2<3 by decide) (l.trans z)

theorem unique (odd : (n+2)%2=1) (x : p.length=n) (y : q.length=n)
    (a : repeated n e p) (b : repeated n e q)
    (u : near n e p r) (v : near n e q r) : p=q := by
  obtain ⟨s,i,g⟩ := u
  obtain ⟨t,j,h⟩ := v
  have corner : wrap n e p (lastPos n) = wrap n e q (lastPos n) := by
    cases xp : wrap n e p (lastPos n) <;> cases xq : wrap n e q (lastPos n) <;>
      cases xr : wrap n e r (lastPos n) <;> simp [xp,xq,xr] at s t ⊢
  have sub : errors (wrap n e p) (wrap n e q) ⊆ {i,j} := by
    intro z m
    have ne := miss.mp m
    by_contra out
    rw [mem_insert,mem_singleton,not_or] at out
    by_cases z0 : z=lastPos n
    · subst z
      exact ne corner
    exact ne ((g _ out.1 z0).trans (h _ out.2 z0).symm)
  apply SwapBits.inject (e:=e) x y
  by_contra neq
  have l := apart odd a b neq
  have z := (card_le_card sub).trans (card_le_two (a:=i) (b:=j))
  exact Nat.not_le_of_gt (show 2<3 by decide) (l.trans z)

def blocked (n r f : ℕ) (e : Bool) : Finset Word := by
  classical
  exact (fibre n r f).filter (repeated n e)

theorem membership {i j} : p∈blocked n i j e ↔ p∈fibre n i j ∧ repeated n e p := by
  classical
  simp [blocked]

theorem subset (n i j : ℕ) (e : Bool) : blocked n i j e ⊆ fibre n i j :=
  fun _ h => (membership.mp h).1

theorem share (odd : (n+2)%2=1) (i j : ℕ) (e : Bool) :
    2*(blocked n i j e).card ≤ (fibre n i j).card := by
  classical
  let B := blocked n i j e
  let A := fibre n i j
  have obtain_one : ∀ p ∈ B, ∃ q ∈ A \ B, near n e p q := by
    intro p b
    obtain ⟨v,d⟩ := membership.mp b
    obtain ⟨len,a,t⟩ := (Masks.member _ _ _ _).mp v
    obtain ⟨q,l,w,u⟩ := SwapBits.find odd len d
    have f : q∈A := (Masks.member _ _ _ _).mpr
      ⟨l,(congrArg Prod.fst w).trans a,(congrArg Prod.snd w).trans t⟩
    exact ⟨q,mem_sdiff.mpr ⟨f,fun k => safe odd d u (membership.mp k).2⟩,u⟩
  let choose : Word → Word := fun p =>
    if m : p∈B then Classical.choose (obtain_one p m) else []
  have ok : ∀ p ∈ B, choose p ∈ A \ B ∧ near n e p (choose p) := by
    intro p m
    simp only [choose,dite_eq_left m]
    exact Classical.choose_spec (obtain_one p m)
  have l : B.card ≤ (A \ B).card := by
    apply card_le_card_of_injOn choose (fun p m => (ok p m).1)
    intro p m q t eq
    have u := (ok p m).2
    have v := (ok q t).2
    rw [eq] at u
    obtain ⟨x,y⟩ := membership.mp m
    obtain ⟨w,z⟩ := membership.mp t
    exact unique odd ((Masks.member _ _ _ _).mp x).1 ((Masks.member _ _ _ _).mp w).1 y z u v
  have g : (A \ B).card+B.card=A.card := card_sdiff_add_card_eq_card (subset _ _ _ _)
  change 2*B.card≤A.card
  omega

theorem separate (odd : (n+2)%2=1) (i j : ℕ) :
    Disjoint (blocked n i j false) (blocked n i j true) := by
  apply disjoint_left.mpr
  intro p f t
  have a := (membership.mp f).2
  have b := (membership.mp t).2
  have sub : errors (wrap n false p) (wrap n true p) ⊆ {(1 : Fin (n+2))} := by
    intro x m
    have v := miss.mp m
    by_cases first : x.val<2
    · by_cases z : x.val=0
      · have g : x=0 := Fin.ext (by rwa [Fin.val_zero])
        subst x
        exact (v rfl).elim
      exact mem_singleton.mpr (Fin.ext (by rw [Fin.val_one];omega))
    have g : 2≤x.val := by omega
    rw [value false p g,value true p g] at v
    contradiction
  have ne : wrap n false p≠wrap n true p := by
    intro eq
    have z := congrFun eq 1
    simp [wrap,indexed] at z
  have l := apart odd a b ne
  have g := card_le_card sub
  rw [card_singleton] at g
  exact Nat.not_le_of_gt (show 1<3 by decide) (l.trans g)

end Partners
