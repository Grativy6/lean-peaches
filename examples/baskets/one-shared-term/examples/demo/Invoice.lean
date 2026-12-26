import CommonTerms
open RunNames LineItems Shortest Withheld Redactions CommonTerms
private theorem change_pool {t m k : Nat} {d : Menu} {p q : Pool}
    (e : ∀ j,j<m → p j=q j) (a : Safe t m k d p) : Safe t m k d q := by
  intro w
  obtain ⟨j,⟨hj,v⟩,good⟩ := a w
  exact ⟨j,⟨hj,Eq.trans (Eq.symm (e j hj)) v⟩,good⟩

def forward0 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
def inverse0 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
def given0 (i b : Nat) : Bool := ([[true, false, false], [false, true, false], [false, false, true]][i]?.getD [])[b]?.getD false
def diff0 : Menu := Pull forward0 given0
def view0 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
def reply0 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
def slot0 (a : Nat) : Nat := [0, 1, 2][a]?.getD 0
theorem exhibit_0 : both (deny (Whole 3 3 diff0)) (both (Exposes 3 3 3 diff0 view0)
    (allN (fun a => implies (ltN a 3)
      (both (ltN (view0 a) 3) (both (ltN (reply0 a) 3)
        (allN (fun b => implies (ltN b 3)
          (eqB (diff0 (reply0 a) (view0 b)) (sameN a b))))))))) := by
  have fail : Exposes 3 3 3 diff0 view0 := by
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
def pool0_1 : Pool := After diff0 Start 0
def pool0_3 : Pool := After diff0 pool0_1 1
private theorem lower0_3 : Safe 3 3 0 diff0 pool0_3 := by
  apply (base_law 3 3 diff0 pool0_3).mpr
  exact ⟨2,by unfold ltN;decide,rfl⟩
private theorem lower0_1 : Safe 3 3 1 diff0 pool0_1 := by
  apply (choice_law 3 3 0 diff0 pool0_1).mpr
  refine ⟨1,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<3 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower0_3
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
private theorem lower0_0 : Safe 3 3 2 diff0 Start := by
  apply (choice_law 3 3 1 diff0 Start).mpr
  refine ⟨0,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<3 at hx
  cases x
  case zero => exact lower0_1
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  omega
theorem claim_0 : Minimum 3 3 3 diff0 view0 := by
  exact (positive_law 3 3 2 diff0 view0).mpr ⟨exhibit_0.2.1,lower0_0⟩
theorem report_0 : Report 3 3 given0 3 0 := by
  have checked : Indexing 3 forward0 inverse0 := by
    intro b h;change b<3 at h
    iterate 3
      cases b
      case zero => exact ⟨by unfold ltN;decide,by unfold ltN;decide,rfl,rfl⟩
      rename_i b
    omega
  have rest : Survivors 3 3 0 diff0 := by
    intro j b hj hi hb
    change 3≤j at hj;change j<3 at hi;change b<3 at hb
    iterate 3
      cases j
      case zero => omega
      rename_i j
    omega
  exact issue_law 3 3 0 forward0 inverse0 given0 3 (show 0<3 by decide)
    checked ⟨view0,claim_0⟩ rest
theorem comparison_0 : Comparison 3 3 given0 3 0 := by
  exact CommonTerms.compare_law 3 3 given0 3 0 (show 0<3 by decide) report_0
