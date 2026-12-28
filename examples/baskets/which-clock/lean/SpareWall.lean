import OneFaded
noncomputable section
namespace SpareWall
open ClockAlgebra ClockRank Crossings ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents TileChoice AllFour Survival FourByThree OneFaded 
set_option maxHeartbeats 7000000
set_option maxRecDepth 8500

def HasY (n : Nat) (z : K) := Agrees n originY originY base z

theorem original_law (n : Nat) : HasY n 9 ∧ HasY n 11 ∧ HasY n 13 ∧ HasY n 15 := by
  obtain ⟨_,a,b,c,d⟩ := AllFour.all_law n (fun _ => True) (fun _ => True) _ _ _ (complete_law n)
  exact ⟨a trivial,b trivial,c trivial,d trivial⟩

theorem short_law (n : Nat) (X Y : K → Prop) (ok : Decides n X Y) (u v z : K)
    (t0 : HasY n u) (t1 : HasY n v) (t2 : HasY n z) (uv : u<v) (vz : v<z)
    (few : ∀ k, YWall k → Y k → k=u ∨ k=v ∨ k=z) : NeedFive X := by
  intro A B C E aw bw cw ew ab bc ce cover
  obtain ⟨xs,_⟩ := AllFour.all_law n (fun _ => True) (fun _ => True) _ _ _ (complete_law n)
  obtain ⟨a,al,ah,av⟩ := instant_law _ _ _ _ _ (xs A ⟨aw,trivial⟩)
  obtain ⟨b,bl,bh,bv⟩ := instant_law _ _ _ _ _ (xs B ⟨bw,trivial⟩)
  obtain ⟨c,cl,ch,cv⟩ := instant_law _ _ _ _ _ (xs C ⟨cw,trivial⟩)
  obtain ⟨e,el,eh,ev⟩ := instant_law _ _ _ _ _ (xs E ⟨ew,trivial⟩)
  obtain ⟨r,rl,rh,rv⟩ := instant_law _ _ _ _ _ t0
  obtain ⟨s,sl,sh,sv⟩ := instant_law _ _ _ _ _ t1
  obtain ⟨t,tl,th,tv⟩ := instant_law _ _ _ _ _ t2
  have f := order_law _ parent_law.2.1 _ _ bl ah (by linarith)
  have f1 := order_law _ parent_law.2.1 _ _ cl bh (by linarith)
  have f2 := order_law _ parent_law.2.1 _ _ el ch (by linarith)
  have f3 := order_law _ parent_law.2.2 _ _ sl rh (by linarith)
  have f4 := order_law _ parent_law.2.2 _ _ tl sh (by linarith)
  obtain ⟨p,q,d,w,bad,i,j⟩ := scene_law n _ _ _ _ _ _ _ al f f1 f2 eh rl f3 f4 th
  apply bad
  apply ok p q d w
  · intro z0 m
    rcases cover _ m with k|k|k|k
    · rw [k,←av];exact i _ (Or.inl rfl)
    · rw [k,←bv];exact i _ (Or.inr (Or.inl rfl))
    · rw [k,←cv];exact i _ (Or.inr (Or.inr (Or.inl rfl)))
    · rw [k,←ev];exact i _ (Or.inr (Or.inr (Or.inr rfl)))
  · have same (k : K) (d0 : YWall k) (y0 : Y k) : Agrees n originY q d k := by
      rcases few k d0 y0 with h|h|h
      · rw [h,←rv];exact j _ (Or.inl rfl)
      · rw [h,←sv];exact j _ (Or.inr (Or.inl rfl))
      · rw [h,←tv];exact j _ (Or.inr (Or.inr rfl))
    exact ⟨same 9 (by simp [YWall]),same 11 (by simp [YWall]),
      same 13 (by simp [YWall]),same 15 (by simp [YWall])⟩

theorem missing_law (n : Nat) (X Y : K → Prop) (ok : Decides n X Y)
    (miss : ¬ EveryY Y) : NeedFive X := by
  obtain ⟨a,b,c,d⟩ := original_law n
  by_cases h9 : Y 9
  case neg =>
    apply short_law n X Y ok _ _ _ b c d (by norm_num) (by norm_num)
    intro v f g
    rcases f with rfl|rfl|rfl|rfl <;> first | exact (h9 g).elim | simp
  by_cases h11 : Y 11
  case neg =>
    apply short_law n X Y ok _ _ _ a c d (by norm_num) (by norm_num)
    intro v f g
    rcases f with rfl|rfl|rfl|rfl <;> first | exact (h11 g).elim | simp
  by_cases h13 : Y 13
  case neg =>
    apply short_law n X Y ok _ _ _ a b d (by norm_num) (by norm_num)
    intro v f g
    rcases f with rfl|rfl|rfl|rfl <;> first | exact (h13 g).elim | simp
  by_cases h15 : Y 15
  case neg =>
    apply short_law n X Y ok _ _ _ a b c (by norm_num) (by norm_num)
    intro v f g
    rcases f with rfl|rfl|rfl|rfl <;> first | exact (h15 g).elim | simp
  exact (miss ⟨h9,h11,h13,h15⟩).elim

def owns (xs : List K) (x : K) := x ∈ xs

theorem width_law (xs : List K) (w : Three (owns xs)) : 3≤xs.length := by
  obtain ⟨a,b,c,ha,hb,hc,ab,bc⟩ := w
  have diff : [a,b,c].Nodup := by simp;grind
  have sub : [a,b,c] ⊆ xs := by
    intro v h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact ha.2
    · exact hb.2
    · exact hc.2
  exact diff.length_le_of_subset sub

theorem extend_law (xs : List K) (w : Three (owns xs)) (enough : NeedFive (owns xs)) :
    5≤xs.length := by
  obtain ⟨a,b,c,ha,hb,hc,ab,bc⟩ := w
  have use (d : K) (hd : XWall d) (u : d≠a) (v : d≠b) (z : d≠c) :
      ∃ e, Use (owns xs) e ∧ e≠a ∧ e≠b ∧ e≠c ∧ e≠d := by
    by_contra! bad
    have cover (e : K) (h : Use (owns xs) e) : e=a ∨ e=b ∨ e=c ∨ e=d := by
      by_cases i : e=a
      · exact .inl i
      by_cases j : e=b
      · exact .inr (.inl j)
      by_cases k : e=c
      · exact .inr (.inr (.inl k))
      exact .inr (.inr (.inr (bad e h i j k)))
    rcases lt_or_gt_of_ne u with s|s
    · apply enough d a b c hd ha.1 hb.1 hc.1 s (by linarith) (by linarith)
      intro e h;have g := cover e h;tauto
    rcases lt_or_gt_of_ne v with r|r
    · apply enough a d b c ha.1 hd hb.1 hc.1 s r (by linarith)
      intro e h;have g := cover e h;tauto
    rcases lt_or_gt_of_ne z with t|t
    · apply enough a b d c ha.1 hb.1 hd hc.1 (by linarith) r t
      intro e h;have g := cover e h;tauto
    exact enough a b c d ha.1 hb.1 hc.1 hd (by linarith) (by linarith) t cover
  have spare : ∃ d, XWall d ∧ d≠a ∧ d≠b ∧ d≠c := by
    by_contra! h
    have u : [1,3,5,7] ⊆ [a,b,c] := by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
      have k : XWall x := by rcases hx with rfl|rfl|rfl|rfl <;> simp [XWall]
      by_cases e : x=a
      · exact .inl e
      by_cases f : x=b
      · exact .inr (.inl f)
      exact .inr (.inr (h x k e f))
    have l := (show ([1,3,5,7]:List K).Nodup by norm_num).length_le_of_subset u
    simp at l
  obtain ⟨d0,w0,a0,b0,c0⟩ := spare
  obtain ⟨d,hd,da,db,dc,_⟩ := use d0 w0 a0 b0 c0
  obtain ⟨e,he,ea,eb,ec,ed⟩ := use d hd.1 da db dc
  have unique : [e,d,a,b,c].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
    grind
  have sub : [e,d,a,b,c] ⊆ xs := by
    intro v h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    · exact he.2
    · exact hd.2
    · exact ha.2
    · exact hb.2
    · exact hc.2
  exact unique.length_le_of_subset sub
end SpareWall
