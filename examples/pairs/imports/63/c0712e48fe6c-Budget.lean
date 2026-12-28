import Reach

namespace Slips.Budget
open Reach

def first (e j : Nat) := 17/e*j + min (17%e) j
def group (e i : Nat) :=
  let b := 17/e
  let a := 17%e
  if i<(b+1)*a then i/(b+1) else a+(i-(b+1)*a)/b
def middle (e j : Nat) := (first e j+first e (j+1)+1)/2
def low (e j : Nat) := 17*first e j+16*(middle e j-first e j)
def high (e j : Nat) := low e j+(first e (j+1)-first e j)

def assign (e x : Nat) :=
  let j := group e (x/17)
  if x<low e j then first e j+(x-17*first e j)/16
  else if x<high e j then 17+j else middle e j+(x-high e j)/16

def origin (e y : Nat) :=
  if y<17 then
    let j := group e y
    if y<middle e j then 17*first e j+16*(y-first e j)
    else high e j+16*(y-middle e j)
  else low e (y-17)

def check (e : Nat) : Bool :=
  (List.range 289).all (fun x =>
    let y := assign e x
    let a := origin e y
    decide (y<17+e ∧ a≤x ∧ x<a+16)) &&
  (cost 17 17 (assign e)==target (17+e))

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem checked : ∀ i : Fin 8,check (i.val+2)=true := by decide +kernel

theorem design (e : Nat) (E : 2≤e ∧ e≤9) :
    works 289 17 (17+e) 16 (assign e) (tail 16) ∧ cost 17 17 (assign e)=target (17+e) := by
  have H := checked ⟨e-2,by omega⟩
  change check (e-2+2)=true at H
  rw [Nat.sub_add_cancel E.1,check,Bool.and_eq_true,beq_iff_eq] at H
  have V (x : Nat) (X : x<289) :
      assign e x<17+e ∧ origin e (assign e x)≤x ∧ x<origin e (assign e x)+16 := by
    have W := List.all_eq_true.mp H.1 x (List.mem_range.mpr X)
    exact of_decide_eq_true W
  refine ⟨⟨fun i I => (V _ I).1,fun i _ => Nat.mod_lt i (by decide : 0<16),?_⟩,H.2⟩
  apply add_tail (by decide)
  intro x y X Y _ K
  have U := V x X
  have B := V y Y
  rw [K] at U
  omega

def budget (s m : Nat) := ∃ f g,works 289 17 s 16 f g ∧ cost 17 17 f≤m

theorem optimum (s m : Nat) : budget s m ↔ 19≤s ∧ target s≤m := by
  constructor
  · rintro ⟨f,g,H,C⟩
    have L := ((together _ _ _ _ (by decide : 0<17)).mp ⟨_,_,H⟩).2
    have := minimum H
    omega
  rintro ⟨A,B⟩
  let e := min (s-17) 9
  obtain ⟨⟨F,G⟩,C⟩ := design e (by unfold e;omega)
  refine ⟨assign e,tail 16,⟨?_,G⟩,?_⟩
  · intro i I
    have := F i I
    unfold e at *
    omega
  · rw [C]
    unfold target at B ⊢
    unfold e
    omega

end Slips.Budget
