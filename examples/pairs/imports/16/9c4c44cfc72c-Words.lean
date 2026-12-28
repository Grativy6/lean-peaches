import RealStart

namespace Slips.Words
open Budget Reach

def original (r : Nat) := ∃ g,works 289 17 32 r (head 17) g

theorem old_price (r : Nat) : original r ↔ 17≤r := by
  constructor
  · rintro ⟨g,_,R,_,H⟩
    apply fit (f:=g) (fun i I => R i (by omega))
    intro i j I J E
    exact (complete_iff _ _ _).mp H i j (by omega) (by omega)
      (by unfold head;omega) E
  · intro B
    exact ⟨tail 17,divide (by decide) (by decide) B (by decide)⟩

def unpack (e y b : Nat) := origin e y+((b+16-origin e y%16)%16)
def right (e x : Nat) := unpack e (assign e x) (x%16)=x
def middle_pair (e : Nat) := assign e 144=8 ∧ assign e 145=8

def test (e : Nat) :=
  (assign e 144==8) && (assign e 145==8) &&
    (List.range 289).all (fun x => unpack e (assign e x) (x%16)==x)

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem checks : ∀ i : Fin 8,test (i.val+2)=true := by decide +kernel

theorem exact (e : Nat) (E : 2≤e ∧ e≤9) :
    middle_pair e ∧ ∀ x,x<289 → right e x := by
  have H := checks ⟨e-2,by omega⟩
  change test (e-2+2)=true at H
  rw [Nat.sub_add_cancel E.1,test,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at H
  exact ⟨H.1,fun x X => eq_of_beq (List.all_eq_true.mp H.2 x (List.mem_range.mpr X))⟩

theorem explicit (e : Nat) (E : 2≤e ∧ e≤9) :
    RealStart.physical (17+e) 16 (assign e) (tail 16) ∧
    cost 17 17 (assign e)=target (17+e) := by
  rw [RealStart.translate]
  exact design e E

theorem cheap (s : Nat) : possible 289 17 s 16 ↔ 19≤s := by
  rw [together _ _ _ _ (by decide)]
  omega

end Slips.Words
