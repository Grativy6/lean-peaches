import Withheld
open RunNames LineItems Shortest Withheld
private theorem change_pool {t m k : Nat} {d : Menu} {p q : Pool}
    (e : ∀ j,j<m → p j=q j) (a : Safe t m k d p) : Safe t m k d q := by
  intro w
  obtain ⟨j,⟨hj,v⟩,good⟩ := a w
  exact ⟨j,⟨hj,Eq.trans (Eq.symm (e j hj)) v⟩,good⟩

def given0 (i b : Nat) : Bool := ([[false, true, false, false], [false, false, true, false], [false, false, false, true], [false, false, false, false]][i]?.getD [])[b]?.getD false
def diff0 : Menu := Public zero given0
theorem claim_0 : Whole 4 4 diff0 := by
  refine ⟨3,by unfold ltN;decide,?_⟩
  intro b h; change b<4 at h
  iterate 4
    cases b
    case zero => rfl
    rename_i b
  omega

def diff1 : Menu := Peak 4 zero given0
def view1 (a : Nat) : Nat := [0, 1, 2, 3][a]?.getD 0
def reply1 (a : Nat) : Nat := [3, 0, 1, 2][a]?.getD 0
def slot1 (a : Nat) : Nat := [1, 2, 3, 0][a]?.getD 0
theorem exhibit_1 : both (deny (Whole 4 4 diff1)) (both (Exposes 4 4 4 diff1 view1)
    (allN (fun a => implies (ltN a 4)
      (both (ltN (view1 a) 4) (both (ltN (reply1 a) 4)
        (allN (fun b => implies (ltN b 4)
          (eqB (diff1 (reply1 a) (view1 b)) (sameN a b))))))))) := by
  have fail : Exposes 4 4 4 diff1 view1 := by
    intro x hx; change x<4 at hx
    refine ⟨slot1 x,?_⟩
    iterate 4
      cases x
      case zero => exact ⟨by unfold ltN;decide,by unfold ltN;decide,rfl⟩
      rename_i x
    omega
  refine ⟨?_,fail,?_⟩
  · rintro ⟨i,hi,matchAll⟩
    obtain ⟨a,_,ha,e⟩ := fail _ hi
    exact Bool.noConfusion (show true=false from Eq.trans (Eq.symm e) (matchAll _ ha))
  · intro a ha; change a<4 at ha
    iterate 4
      cases a
      case zero =>
        refine ⟨by unfold ltN;decide,by unfold ltN;decide,?_⟩
        intro b hb; change b<4 at hb
        iterate 4
          cases b
          case zero => rfl
          rename_i b
        omega
      rename_i a
    omega
def pool1_2 : Pool := After diff1 Start 1
def pool1_6 : Pool := After diff1 pool1_2 2
def pool1_14 : Pool := After diff1 pool1_6 3
private theorem lower1_14 : Safe 4 4 0 diff1 pool1_14 := by
  apply (base_law 4 4 diff1 pool1_14).mpr
  exact ⟨3,by unfold ltN;decide,rfl⟩
private theorem lower1_6 : Safe 4 4 1 diff1 pool1_6 := by
  apply (choice_law 4 4 0 diff1 pool1_6).mpr
  refine ⟨2,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<4 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower1_14
  rename_i x
  omega
private theorem lower1_2 : Safe 4 4 2 diff1 pool1_2 := by
  apply (choice_law 4 4 1 diff1 pool1_2).mpr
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
private theorem lower1_0 : Safe 4 4 3 diff1 Start := by
  apply (choice_law 4 4 2 diff1 Start).mpr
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
theorem claim_1 : Minimum 4 4 4 diff1 view1 := by
  exact (positive_law 4 4 3 diff1 view1).mpr ⟨exhibit_1.2.1,lower1_0⟩
theorem report_0 : both (MayMatch 4 4 zero given0) (allN (fun r => iffP (Possible 4 4 zero given0 r) (both (ltN zero r) (leN r 4)))) := by
  constructor
  · exact (match_law _ _ _ _).mpr claim_0
  · obtain ⟨u,⟨w,opt⟩,span⟩ := interval_law 4 4 zero given0 (show 0<4 by decide) (show 0<4 by decide)
    have e : u=4 := unique_law _ _ _ _ _ _ _ opt claim_1
    subst u;exact span
