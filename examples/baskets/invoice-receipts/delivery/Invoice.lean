import Withheld
open RunNames LineItems Shortest Withheld
private theorem change_pool {t m k : Nat} {d : Menu} {p q : Pool}
    (e : ∀ j,j<m → p j=q j) (a : Safe t m k d p) : Safe t m k d q := by
  intro w
  obtain ⟨j,⟨hj,v⟩,good⟩ := a w
  exact ⟨j,⟨hj,Eq.trans (Eq.symm (e j hj)) v⟩,good⟩

def given0 (i b : Nat) : Bool := ([[false, true, false, false], [false, false, true, false], [false, false, false, true]][i]?.getD [])[b]?.getD false
def diff0 : Menu := Public zero given0
def view0 (a : Nat) : Nat := [1, 2, 3][a]?.getD 0
def reply0 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
def slot0 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
theorem exhibit_0 : both (deny (Whole 4 3 diff0)) (both (Exposes 4 3 3 diff0 view0)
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
def pool0_2 : Pool := After diff0 Start 1
def pool0_6 : Pool := After diff0 pool0_2 2
private theorem lower0_6 : Safe 4 3 0 diff0 pool0_6 := by
  apply (base_law 4 3 diff0 pool0_6).mpr
  exact ⟨2,by unfold ltN;decide,rfl⟩
private theorem lower0_2 : Safe 4 3 1 diff0 pool0_2 := by
  apply (choice_law 4 3 0 diff0 pool0_2).mpr
  refine ⟨1,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<4 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower0_6
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
private theorem lower0_0 : Safe 4 3 2 diff0 Start := by
  apply (choice_law 4 3 1 diff0 Start).mpr
  refine ⟨0,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<4 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower0_2
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
theorem claim_0 : Minimum 4 3 3 diff0 view0 := by
  exact (positive_law 4 3 2 diff0 view0).mpr ⟨exhibit_0.2.1,lower0_0⟩

def diff1 : Menu := Peak 4 zero given0
def view1 (a : Nat) : Nat := [1, 2, 3][a]?.getD 0
def reply1 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
def slot1 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
theorem exhibit_1 : both (deny (Whole 4 3 diff1)) (both (Exposes 4 3 3 diff1 view1)
    (allN (fun a => implies (ltN a 3)
      (both (ltN (view1 a) 4) (both (ltN (reply1 a) 3)
        (allN (fun b => implies (ltN b 3)
          (eqB (diff1 (reply1 a) (view1 b)) (sameN a b))))))))) := by
  have fail : Exposes 4 3 3 diff1 view1 := by
    intro x hx; change x<3 at hx
    refine ⟨slot1 x,?_⟩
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
def pool1_2 : Pool := After diff1 Start 1
def pool1_6 : Pool := After diff1 pool1_2 2
private theorem lower1_6 : Safe 4 3 0 diff1 pool1_6 := by
  apply (base_law 4 3 diff1 pool1_6).mpr
  exact ⟨2,by unfold ltN;decide,rfl⟩
private theorem lower1_2 : Safe 4 3 1 diff1 pool1_2 := by
  apply (choice_law 4 3 0 diff1 pool1_2).mpr
  refine ⟨1,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<4 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower1_6
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
private theorem lower1_0 : Safe 4 3 2 diff1 Start := by
  apply (choice_law 4 3 1 diff1 Start).mpr
  refine ⟨0,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<4 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower1_2
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
theorem claim_1 : Minimum 4 3 3 diff1 view1 := by
  exact (positive_law 4 3 2 diff1 view1).mpr ⟨exhibit_1.2.1,lower1_0⟩
theorem report_0 : both (deny (MayMatch 4 3 zero given0)) (allN (fun r => iffP (Possible 4 3 zero given0 r) (both (ltN zero r) (leN r 3)))) := by
  constructor
  · intro h
    have b := (match_law _ _ _ _).mp h
    exact (find_law _ _ _).mpr ⟨3,view0,claim_0⟩ b
  · obtain ⟨u,⟨w,opt⟩,span⟩ := interval_law 4 3 zero given0 (show 0<4 by decide) (show 0<3 by decide)
    have e : u=3 := unique_law _ _ _ _ _ _ _ opt claim_1
    subst u;exact span
