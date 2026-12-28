import OldWalls
noncomputable section
namespace OldOneMotion
open OldLens OldCommonCell OldLattice OldSamePoint OldMotionArc OldGlide OldWalls
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192



def Trace (view : Plan) (f g : K → K) :=
  Continuous f ∧ Continuous g ∧ Rising 0 1 f ∧ Rising 0 1 g ∧
  ∀ t : K, 0 ≤ t → t ≤ 1 → MatchAt view t (f t) (g t)

theorem start_law : posX 0 < wall 1689000000 ∧ wall 1689000000 < posX 1 := by
  norm_num [posX,numerX,denom,wall,embed]

theorem trace_law {view : Plan} (safe : Clean view) : ∃ f g : K → K, Trace view f g := by
  obtain ⟨x,y,p⟩ := point_law safe 0 le_rfl (by norm_num)
  obtain ⟨u,v,q⟩ := point_law safe 1 (by norm_num) le_rfl
  have left : x < wall 1689000000 := lt_of_not_ge
    (fun a => (not_le.mpr start_law.1) ((p.2.1 1689000000 (clear_law _ _ (.inl rfl))).2.mpr a))
  have right : wall 1689000000 < u := lt_of_not_ge
    (fun a => (not_le.mpr start_law.2) ((q.2.1 1689000000 (clear_law _ _ (.inl rfl))).1.mpr a))
  obtain ⟨l,_,k,_⟩ := interior_law 0 le_rfl (by norm_num)
  obtain ⟨_,h,_,j⟩ := interior_law 1 (by norm_num) le_rfl
  have xl : wall 1688000000 ≤ posX 0 := by norm_num [wall,embed];linarith
  have xh : posX 1 ≤ wall 1692000000 := by norm_num [wall,embed];linarith
  have yl : wall (-174000000) ≤ posY 0 := by norm_num [wall,embed];linarith
  have yh : posY 1 ≤ wall (-172000000) := by norm_num [wall,embed];linarith
  obtain ⟨f,ct,_,_,inc,m⟩ := travel_law safe 6000001 0 1 _ _ _ _ _ _ _ _
    le_rfl (by norm_num) le_rfl p q (lt_trans left right) xl xh yl yh (by decide)
  refine ⟨f,height ∘ f,ct,continuous_law.2.2.comp ct,inc,?_,m⟩
  intro a b ha ab hb
  exact (increasing_law (m a ha (by linarith)).1 (m b (by linarith) hb).1).mp (inc _ _ ha ab hb)

theorem distance_law {view : Plan} (x y : K) (same : Same view x y) : abs (x-y)<2/2000000 := by
  obtain ⟨l,h,pl,ph,⟨_,b⟩|⟨_,step,p,q,_⟩⟩ := span_law view x
  · have eq := le_antisymm ((same l pl).1.mp b.le) ((same l pl).2.mp b.ge)
    rw [b,eq,sub_self,abs_zero];norm_num
  · have f : wall l<y := lt_of_not_ge (fun w => (not_le.mpr p) ((same l pl).1.mpr w))
    have g : y<wall h := lt_of_not_ge (fun w => (not_le.mpr q) ((same h ph).2.mpr w))
    have width := step_law l h step
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
end OldOneMotion
