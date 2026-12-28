import OldOneMotion
noncomputable section
namespace OldOrders
open OldLens OldLattice OldFineGrid OldCommonCell OldSamePoint OldMotionArc OldGlide OldWalls OldOneMotion
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

def OldReports (view : Plan) (x u : K) :=
  ∀ i : Int, view i = true → (x ≤ wall i ↔ u ≤ wall i) ∧ (wall i ≤ x ↔ wall i ≤ u)

def Answers (view : Plan) (r x y : K) :=
  OldCommonCell.eval rival x y=0 ∧ OldReports view (posX r) x ∧ OldReports view (posY r) y

def PerTime (view : Plan) :=
  ∀ r : K, 0 ≤ r → r ≤ 1 → ∃ x y : K, Answers view r x y

def OneTrip (view : Plan) :=
  ∃ f g : K → K, Continuous f ∧ Continuous g ∧ Rising 0 1 f ∧ Rising 0 1 g ∧
    ∀ t : K, 0 ≤ t → t ≤ 1 → Answers view t (f t) (g t)

theorem crossing_time (i : Int) (lo : 1688076732 < i) (hi : i ≤ 1690286444) :
    ∃ t : K, 0<t ∧ t<1 ∧ posX t=wall i := by
  have a : posX 0 < wall 1688076733 := by norm_num [wall,embed,posX,numerX,denom]
  have b : wall 1690286444 < posX 1 := by norm_num [wall,embed,posX,numerX,denom]
  exact meeting_law 0 1 _ posX trueX continuous_law.1 (fun t s w => (source_law t s w).1)
    le_rfl zero_lt_one le_rfl (lt_of_lt_of_le a (wall_law _ _ (by omega))) (lt_of_le_of_lt (wall_law _ _ hi) b)

theorem breaks_law (view : Plan) (i j : Int) (bad : Conflict i j)
    (vi : view i=true) (vj : view j=true) :
    ∃ r : K, 0<r ∧ r<1 ∧ posX r=wall i ∧ wall j < posY r ∧
      ∀ x y, ¬ Answers view r x y := by
  obtain ⟨pos,neg,ix,iy,jx,jy⟩ := switch_law i j bad
  obtain ⟨r,lo,hi,eq⟩ := crossing_time i ix iy
  have a : 0 < (value original i j scale:ℝ) := by exact_mod_cast pos
  have b : (value rival i j scale:ℝ) < 0 := by exact_mod_cast neg
  rw [vertex_law] at a b
  have hp : 0 < OldCommonCell.eval original (wall i) (wall j) := by linarith
  have en : OldCommonCell.eval rival (wall i) (wall j) < 0 := by linarith
  have wi : World (wall i) (wall j) := by
    have g1 := wall_law _ _ ix.le
    have g2 := wall_law _ _ iy
    have g3 := wall_law _ _ jx.le
    have g4 := wall_law _ _ jy
    norm_num [wall,embed] at g1 g2 g3 g4
    unfold World wall embed
    constructor <;> [linarith;constructor <;> [linarith;constructor <;> linarith]]
  have above : wall j < posY r := by
    by_contra! h
    obtain ⟨a1,a2,a3,a4⟩ := interior_law r lo.le hi.le
    have inside : World (posX r) (posY r) := ⟨by linarith,a2.trans (by norm_num),by linarith,by linarith⟩
    have p := ordered_law _ _ _ _ wi inside eq.ge h
    have e := parent_law r lo.le hi.le
    linarith
  refine ⟨r,lo,hi,eq,above,?_⟩
  rintro x y ⟨hit,xc,yc⟩
  have sameX := le_antisymm ((xc i vi).1.mp eq.le) ((xc i vi).2.mp eq.ge)
  subst x
  have up := (yc j vj).2.mp above.le
  have slope : ySlope (wall i) (wall j) y < 0 := by
    obtain ⟨l,_,k,_⟩ := wi
    norm_num [ySlope,embed,rival,conic,bb,cc,ee]
    linarith
  have step := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr up) slope.le
  have d := difference_law (wall i) (wall j) (wall i) y
  rw [sub_self (wall i),zero_mul,zero_add] at d
  linarith

theorem clean_law {view : Plan} (p : PerTime view) : Clean view := by
  intro i j bad a b
  obtain ⟨r,lo,hi,_,_,n⟩ := breaks_law view i j bad a b
  obtain ⟨x,y,h⟩ := p r lo.le hi.le
  exact n x y h

theorem time_law {view : Plan} (p : OneTrip view) : PerTime view := by
  obtain ⟨f,g,_,_,_,_,h⟩ := p
  exact fun t a b => ⟨f t,g t,h t a b⟩

theorem motion_law {view : Plan} (h : Clean view) : OneTrip view := by
  obtain ⟨f,g,c,d,hf,hg,w⟩ := trace_law h
  refine ⟨f,g,c,d,hf,hg,?_⟩
  intro t a b
  obtain ⟨z,x,y⟩ := w t a b
  exact ⟨z.2,fun i k => x i (.inl k),fun i k => y i (.inl k)⟩

theorem trip_iff (view : Plan) : OneTrip view ↔ Clean view :=
  ⟨fun h => clean_law (time_law h),motion_law⟩

theorem lift_iff (view : Plan) : PerTime view ↔ OneTrip view :=
  ⟨fun h => motion_law (clean_law h),time_law⟩
end OldOrders
