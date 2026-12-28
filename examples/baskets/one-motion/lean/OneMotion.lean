import Walls
noncomputable section
namespace OneMotion
open CommonCell Lattice SamePoint MotionArc Glide Walls
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192



def Trace (f g : K → K) :=
  Continuous f ∧ Continuous g ∧ Rising 0 1 f ∧ Rising 0 1 g ∧
  ∀ t : K, 0 ≤ t → t ≤ 1 → MatchAt t (f t) (g t)

theorem start_law : posX 0 < wall 1689000000 ∧ wall 1689000000 < posX 1 := by
  norm_num [posX,numerX,denom,wall,embed]

theorem trace_law : ∃ f g : K → K, Trace f g := by
  obtain ⟨x,y,p⟩ := point_law 0 le_rfl (by norm_num)
  obtain ⟨u,v,q⟩ := point_law 1 (by norm_num) le_rfl
  have left : x < wall 1689000000 := lt_of_not_ge
    (fun a => (not_le.mpr start_law.1) ((p.2.1 _).2.mpr a))
  have right : wall 1689000000 < u := lt_of_not_ge
    (fun a => (not_le.mpr start_law.2) ((q.2.1 _).1.mpr a))
  obtain ⟨l,_,k,_⟩ := interior_law 0 le_rfl (by norm_num)
  obtain ⟨_,h,_,j⟩ := interior_law 1 (by norm_num) le_rfl
  have xl : wall 1688000000 ≤ posX 0 := by norm_num [wall,embed];linarith
  have xh : posX 1 ≤ wall 1692000000 := by norm_num [wall,embed];linarith
  have yl : wall (-174000000) ≤ posY 0 := by norm_num [wall,embed];linarith
  have yh : posY 1 ≤ wall (-172000000) := by norm_num [wall,embed];linarith
  obtain ⟨f,ct,_,_,inc,m⟩ := travel_law 6000001 0 1 _ _ _ _ _ _ _ _
    le_rfl (by norm_num) le_rfl p q (lt_trans left right) xl xh yl yh (by decide)
  refine ⟨f,height ∘ f,ct,continuous_law.2.2.comp ct,inc,?_,m⟩
  intro a b ha ab hb
  exact (increasing_law (m a ha (by linarith)).1 (m b (by linarith) hb).1).mp (inc _ _ ha ab hb)

theorem cut_law (x y : K) (same : Same x y) (i : Int) :
    x = wall i ↔ y = wall i := by
  obtain ⟨a,b⟩ := same i
  exact ⟨fun h => le_antisymm (a.mp h.le) (b.mp h.ge),fun h => le_antisymm (a.mpr h.le) (b.mpr h.ge)⟩

theorem distance_law (x y : K) (same : Same x y) : abs (x-y)<1/2000000 := by
  obtain ⟨l,h,⟨a,b⟩|⟨e,p,q⟩⟩ := span_law x
  · have u := (cut_law _ _ same l).mp b
    rw [b,u,sub_self,abs_zero];norm_num
  · have f : wall l<y := lt_of_not_ge (fun w => (not_le.mpr p) ((same l).1.mpr w))
    have g : y<wall h := lt_of_not_ge (fun w => (not_le.mpr q) ((same h).2.mpr w))
    have width : wall h-wall l = 1/2000000 := by rw [e];unfold wall embed;push_cast;ring
    exact abs_lt.mpr ⟨by linarith,by linarith⟩

def Records (f g : K → K) :=
  ∀ t : K, 0 ≤ t → t ≤ 1 →
    CommonCell.eval rival (f t) (g t)=0 ∧ SameReadings (posX t) (f t) ∧ SameReadings (posY t) (g t) ∧
    (∀ i : Int, (posX t=wall i ↔ f t=wall i) ∧ (posY t=wall i ↔ g t=wall i)) ∧
    abs (posX t-f t)<1/2000000 ∧ abs (posY t-g t)<1/2000000

theorem records_law (f g : K → K) (h : Trace f g) : Records f g := by
  intro t a b
  obtain ⟨on0,x,y⟩ := h.2.2.2.2 t a b
  exact ⟨on0.2,reading_law _ _ (compares_law _ _ x),reading_law _ _ (compares_law _ _ y),
    fun i => ⟨cut_law _ _ x i,cut_law _ _ y i⟩,distance_law _ _ x,distance_law _ _ y⟩

theorem continuous_rival_law :
    0 < disc original ∧ det original ≠ 0 ∧ disc rival < 0 ∧ det rival ≠ 0 ∧
    ∃ f g : K → K, Trace f g ∧ Records f g := by
  obtain ⟨f,g,h⟩ := trace_law
  exact ⟨shapes_law.1,shapes_law.2.2.1,shapes_law.2.1,shapes_law.2.2.2,f,g,h,records_law f g h⟩
end OneMotion
