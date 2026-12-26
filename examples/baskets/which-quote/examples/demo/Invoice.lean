import LineItems
open RunNames LineItems

def diff0 (i b : Nat) : Bool := ([[true, false, false, false], [false, true, false, false], [false, false, true, false]][i]?.getD [])[b]?.getD false
def view0 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
def reply0 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
def slot0 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
theorem claim_0 : both (deny (Whole 4 3 diff0)) (both (Exposes 4 3 3 diff0 view0)
    (allN (fun a => implies (ltN a 3)
      (both (ltN (view0 a) 4) (both (ltN (reply0 a) 3)
        (allN (fun b => implies (ltN b 3)
          (eqB (diff0 (reply0 a) (view0 b)) (sameN a b))))))))) := by
  have fail : Exposes 4 3 3 diff0 view0 := by
    intro x hx; change x<3 at hx
    refine ⟨slot0 x,?_⟩
    iterate 3
      cases x
      case zero => exact ⟨by unfold ltN;decide,by unfold ltN;decide,rfl⟩
      rename_i x
    omega
  refine ⟨?_,fail,?_⟩
  · rintro ⟨i,hi,matchAll⟩
    obtain ⟨a,_,ha,e⟩ := fail _ hi
    exact Bool.noConfusion (show true=false from Eq.trans (Eq.symm e) (matchAll _ ha))
  · intro a ha; change a<3 at ha
    iterate 3
      cases a
      case zero =>
        refine ⟨by unfold ltN;decide,by unfold ltN;decide,?_⟩
        intro b hb; change b<3 at hb
        iterate 3
          cases b
          case zero => rfl
          rename_i b
        omega
      rename_i a
    omega
