import CommonTerms
open RunNames LineItems Shortest Withheld Redactions CommonTerms
private theorem change_pool {t m k : Nat} {d : Menu} {p q : Pool}
    (e : ∀ j,j<m → p j=q j) (a : Safe t m k d p) : Safe t m k d q := by
  intro w
  obtain ⟨j,⟨hj,v⟩,good⟩ := a w
  exact ⟨j,⟨hj,Eq.trans (Eq.symm (e j hj)) v⟩,good⟩

def forward0 (a : Nat) : Nat := [0, 1, 2, 3][a]?.getD 0
def inverse0 (a : Nat) : Nat := [0, 1, 2, 3][a]?.getD 0
def given0 (i b : Nat) : Bool := ([[false, false, true, true], [false, true, false, true], [false, true, true, false], [true, false, false, true]][i]?.getD [])[b]?.getD false
def diff0 : Menu := Pull forward0 given0
def view0 (a : Nat) : Nat := [1, 3][a]?.getD 0
def reply0 (a : Nat) : Nat := [2, 0][a]?.getD 0
def slot0 (a : Nat) : Nat := [1, 0, 0, 1][a]?.getD 0
theorem exhibit_0 : both (deny (Whole 4 4 diff0)) (both (Exposes 4 4 2 diff0 view0)
    (allN (fun a => implies (ltN a 2)
      (both (ltN (view0 a) 4) (both (ltN (reply0 a) 4)
        (allN (fun b => implies (ltN b 2)
          (eqB (diff0 (reply0 a) (view0 b)) (sameN a b))))))))) := by
  have fail : Exposes 4 4 2 diff0 view0 := by
    intro x hx; change x<4 at hx
    refine ⟨slot0 x,?_⟩
    iterate 4
      cases x
      case zero => exact ⟨by unfold ltN;decide,by unfold ltN;decide,rfl⟩
      rename_i x
    omega
  refine ⟨?_,fail,?_⟩
  · rintro ⟨i,hi,matchAll⟩
    obtain ⟨a,_,ha,e⟩ := fail _ hi
    exact Bool.noConfusion (show true=false from Eq.trans (Eq.symm e) (matchAll _ ha))
  · intro a ha; change a<2 at ha
    iterate 2
      cases a
      case zero =>
        refine ⟨by unfold ltN;decide,by unfold ltN;decide,?_⟩
        intro b hb; change b<2 at hb
        iterate 2
          cases b
          case zero => rfl
          rename_i b
        omega
      rename_i a
    omega
def pool0_4 : Pool := After diff0 Start 2
def pool0_8 : Pool := After diff0 Start 3
private theorem lower0_8 : Safe 4 4 0 diff0 pool0_8 := by
  apply (base_law 4 4 diff0 pool0_8).mpr
  exact ⟨2,by unfold ltN;decide,rfl⟩
private theorem lower0_4 : Safe 4 4 0 diff0 pool0_4 := by
  apply (base_law 4 4 diff0 pool0_4).mpr
  exact ⟨1,by unfold ltN;decide,rfl⟩
private theorem lower0_0 : Safe 4 4 1 diff0 Start := by
  apply (choice_law 4 4 0 diff0 Start).mpr
  refine ⟨0,⟨by unfold ltN;decide,rfl⟩,?_⟩
  intro x hx hit; change x<4 at hx
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact Bool.noConfusion (show false=true from hit)
  rename_i x
  cases x
  case zero => exact lower0_4
  rename_i x
  cases x
  case zero => exact lower0_8
  rename_i x
  omega
theorem claim_0 : Minimum 4 4 2 diff0 view0 := by
  exact (positive_law 4 4 1 diff0 view0).mpr ⟨exhibit_0.2.1,lower0_0⟩
theorem report_0 : Report 4 4 given0 2 0 := by
  have checked : Indexing 4 forward0 inverse0 := by
    intro b h;change b<4 at h
    iterate 4
      cases b
      case zero => exact ⟨by unfold ltN;decide,by unfold ltN;decide,rfl,rfl⟩
      rename_i b
    omega
  have rest : Survivors 4 4 0 diff0 := by
    intro j b hj hi hb
    change 4≤j at hj;change j<4 at hi;change b<4 at hb
    iterate 4
      cases j
      case zero => omega
      rename_i j
    omega
  exact issue_law 4 4 0 forward0 inverse0 given0 2 (show 0<4 by decide)
    checked ⟨view0,claim_0⟩ rest
theorem comparison_0 : Comparison 4 4 given0 2 0 := by
  exact CommonTerms.compare_law 4 4 given0 2 0 (show 0<4 by decide) report_0
