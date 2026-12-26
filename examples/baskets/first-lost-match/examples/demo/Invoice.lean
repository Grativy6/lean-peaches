import FirstReview
open RunNames LineItems Shortest Withheld Redactions KeepQuotes FirstReview
private theorem change_pool {t m k : Nat} {d : Menu} {p q : Pool}
    (e : ∀ j,j<m → p j=q j) (a : Safe t m k d p) : Safe t m k d q := by
  intro w
  obtain ⟨j,⟨hj,v⟩,good⟩ := a w
  exact ⟨j,⟨hj,Eq.trans (Eq.symm (e j hj)) v⟩,good⟩

def raw0 (i b : Nat) : Bool := ([[true, false], [false, true], [false, false], [false, false]][i]?.getD [])[b]?.getD false
def groups0 (a : Nat) : Nat := [0, 0, 1, 0][a]?.getD 0
def kept0 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0

def diff0 : Menu := Delta 2 raw0 groups0 kept0 0
theorem claim_0 : Whole 3 3 diff0 := by
  refine ⟨0,by unfold ltN;decide,?_⟩
  intro b h; change b<3 at h
  iterate 3
    cases b
    case zero => rfl
    rename_i b
  omega

def diff1 : Menu := Delta 2 raw0 groups0 kept0 1
theorem claim_1 : Whole 3 3 diff1 := by
  refine ⟨1,by unfold ltN;decide,?_⟩
  intro b h; change b<3 at h
  iterate 3
    cases b
    case zero => rfl
    rename_i b
  omega

def diff2 : Menu := Delta 2 raw0 groups0 kept0 2
theorem claim_2 : Whole 3 3 diff2 := by
  refine ⟨2,by unfold ltN;decide,?_⟩
  intro b h; change b<3 at h
  iterate 3
    cases b
    case zero => rfl
    rename_i b
  omega

def diff3 : Menu := Delta 2 raw0 groups0 kept0 3
def view3 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
def reply3 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
def slot3 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
theorem exhibit_3 : both (deny (Whole 3 3 diff3)) (both (Exposes 3 3 3 diff3 view3)
    (allN (fun a => implies (ltN a 3)
      (both (ltN (view3 a) 3) (both (ltN (reply3 a) 3)
        (allN (fun b => implies (ltN b 3)
          (eqB (diff3 (reply3 a) (view3 b)) (sameN a b))))))))) := by
  have fail : Exposes 3 3 3 diff3 view3 := by
    intro x hx; change x<3 at hx
    refine ⟨slot3 x,?_⟩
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
def pool3_1 : Pool := After diff3 Start 0
def pool3_3 : Pool := After diff3 pool3_1 1
private theorem lower3_3 : Safe 3 3 0 diff3 pool3_3 := by
  apply (base_law 3 3 diff3 pool3_3).mpr
  exact ⟨2,by unfold ltN;decide,rfl⟩
private theorem lower3_1 : Safe 3 3 1 diff3 pool3_1 := by
  apply (choice_law 3 3 0 diff3 pool3_1).mpr
  refine ⟨1,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<3 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower3_3
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
private theorem lower3_0 : Safe 3 3 2 diff3 Start := by
  apply (choice_law 3 3 1 diff3 Start).mpr
  refine ⟨0,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<3 at hx
  cases x
  case zero => exact lower3_1
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
theorem claim_3 : Minimum 3 3 3 diff3 view3 := by
  exact (positive_law 3 3 2 diff3 view3).mpr ⟨exhibit_3.2.1,lower3_0⟩

theorem report_0 (h : Nat) (hh : 0<h) : Earliest 2 h 4 raw0 groups0 3 kept0 3 := by
  have fit : Fits 3 4 kept0 := by
    intro b hb; change b<3 at hb
    iterate 3
      cases b
      case zero => unfold ltN;decide
      rename_i b
    omega
  apply (FirstReview.price_law 2 h 4 raw0 groups0 3 kept0 3 hh fit).mpr
  refine ⟨⟨3,by unfold ltN;decide,view3,claim_3⟩,?_⟩
  intro b hb; change b<4 at hb
  cases b
  case zero => exact Or.inl claim_0
  rename_i b
  cases b
  case zero => exact Or.inl claim_1
  rename_i b
  cases b
  case zero => exact Or.inl claim_2
  rename_i b
  cases b
  case zero => exact Or.inr ⟨3,⟨view3,claim_3⟩,by unfold leN;decide⟩
  rename_i b
  omega
theorem witness_0 (h : Nat) (hh : 0<h) : both (InScope 2 h 4 raw0 groups0 (Screen 2 raw0 groups0 3))
    (both (FitsView (addN 2 h) 3 (Screen 2 raw0 groups0 3) (Lift 2 raw0 3 view3) 3)
      (deny (Has (addN 2 h) 3 3 (Pull kept0 (Screen 2 raw0 groups0 3)) (Lift 2 raw0 3 view3)))) := by
  obtain ⟨a,b⟩ := FirstReview.realize_law 2 h raw0 groups0 3 kept0 3 3 view3 hh
  exact ⟨screen_law _ _ _ _ _ _,a,(view_law _ _ _ _ _).mpr (b claim_3.1)⟩
