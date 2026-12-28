import OneMotion
import WallCount
noncomputable section
namespace MotionEvents
open CommonCell Lattice SamePoint MotionArc Glide Walls OneMotion WallCount
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192



def Hits (f g : K → K) (n : Int) (t : K) :=
  0<t ∧ t<1 ∧ ((slotX n ∧ f t=wall (xCut n)) ∨ (slotY n ∧ g t=wall (yCut n)))

def Event (t : K) := 0<t ∧ t<1 ∧ ∃ i : Int, posX t=wall i ∨ posY t=wall i

theorem x_range_law (i : Int) : xInside i ↔ posX 0<wall i ∧ wall i<posX 1 := by
  have a : xInside i ↔ (2000000:ℝ)*16389537 < i*19418 ∧
      i*(239698092:ℝ) < 2000000*202579217873 := by
    unfold xInside bothI below
    norm_cast
  rw [a]
  norm_num [posX,numerX,denom,wall,embed]
  constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith

theorem y_range_law (i : Int) : yInside i ↔ posY 0<wall i ∧ wall i<posY 1 := by
  have a : yInside i ↔ (2000000:ℝ)*(-8409999) < i*97090 ∧
      i*(239698092:ℝ) < 2000000*(-20654479409) := by
    unfold yInside bothI below
    norm_cast
  rw [a]
  norm_num [posY,numerY,denom,wall,embed]
  constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith

theorem no_vertex_law (i j : Int) (t : K) (lo : 0 ≤ t) (hi : t ≤ 1)
    (x : posX t=wall i) (y : posY t=wall j) : False := by
  have p := interior_law _ lo hi
  rw [x,y] at p
  obtain ⟨_,q⟩ := range_law _ _ i j p (by linarith) (by linarith) (by linarith) (by linarith)
  have e := parent_law _ lo hi
  rw [x,y] at e
  rcases q with h|h <;> linarith

theorem hit_law (n : Int) (h : available n) : ∃ t : K, Hits posX posY n t := by
  rcases (split_law n).mp h with a|b
  · obtain ⟨l,r⟩ := (x_range_law _).mp (x_forward _ a).1
    obtain ⟨t,lo,hi,eq⟩ := meeting_law 0 1 (wall (xCut n)) posX trueX continuous_law.1
      (fun t p q => (source_law t p q).1) le_rfl (by norm_num) le_rfl l r
    exact ⟨t,lo,hi,.inl ⟨a,eq⟩⟩
  · obtain ⟨l,r⟩ := (y_range_law _).mp (y_forward _ b).1
    obtain ⟨t,lo,hi,eq⟩ := meeting_law 0 1 (wall (yCut n)) posY trueY continuous_law.2.1
      (fun t p q => (source_law t p q).2) le_rfl (by norm_num) le_rfl l r
    exact ⟨t,lo,hi,.inr ⟨b,eq⟩⟩

theorem unique_time_law (n : Int) (s t : K) (a : Hits posX posY n s) (b : Hits posX posY n t) :
    s=t := by
  obtain ⟨lo,hi,w⟩ := a
  obtain ⟨p,q,v⟩ := b
  have eq : posX s=posX t ∨ posY s=posY t := by
    rcases w with ⟨i,h⟩|⟨i,h⟩ <;> rcases v with ⟨j,g⟩|⟨j,g⟩
    · exact .inl (h.trans g.symm)
    · exact False.elim (disjoint_law n i j)
    · exact False.elim (disjoint_law n j i)
    · exact .inr (h.trans g.symm)
  rcases lt_trichotomy s t with h|h|h
  · have u := progress_law _ _ lo.le h q.le
    rcases eq with z|z <;> linarith
  · exact h
  · have u := progress_law _ _ p.le h hi.le
    rcases eq with z|z <;> linarith

theorem index_law (t : K) (e : Event t) : ∃ n : Int, available n ∧ Hits posX posY n t := by
  obtain ⟨a,b,i,h⟩ := e
  obtain ⟨p,q⟩ := progress_law _ _ le_rfl a b.le
  obtain ⟨r,s⟩ := progress_law _ _ a.le b le_rfl
  rcases h with x|y
  · obtain ⟨j,k⟩ := x_backward i ((x_range_law i).mpr ⟨by linarith,by linarith⟩)
    exact ⟨xRank i,(split_law _).mpr (.inl j),a,b,.inl ⟨j,by rw [k,x]⟩⟩
  · obtain ⟨j,k⟩ := y_backward i ((y_range_law i).mpr ⟨by linarith,by linarith⟩)
    exact ⟨yRank i,(split_law _).mpr (.inr j),a,b,.inr ⟨j,by rw [k,y]⟩⟩

theorem unique_index_law (t : K) (n m : Int) (a : Hits posX posY n t) (b : Hits posX posY m t) :
    n=m := by
  obtain ⟨l,r,u⟩ := a
  have one (i j : Int) (h : wall i=wall j) : i=j := by
    unfold wall embed at h
    have k : (i:K) = (j:K) := by linarith
    exact_mod_cast k
  rcases u with ⟨_,p⟩|⟨_,p⟩ <;> rcases b.2.2 with ⟨_,q⟩|⟨_,q⟩
  · have z := one _ _ (p.symm.trans q);unfold xCut at z;omega
  · exact False.elim (no_vertex_law _ _ t l.le r.le p q)
  · exact False.elim (no_vertex_law _ _ t l.le r.le q p)
  · have z := one _ _ (p.symm.trans q);unfold yCut at z;omega

theorem transport_law (f g : K → K) (walk : Trace f g) (n : Int) (t : K) :
    Hits posX posY n t ↔ Hits f g n t := by
  have p (lo : 0<t) (hi : t<1) := (records_law _ _ walk t lo.le hi.le).2.2.2.1
  constructor
  · rintro ⟨l,h,w⟩
    exact ⟨l,h,by rw [←(p l h (xCut n)).1,←(p l h (yCut n)).2];exact w⟩
  · rintro ⟨l,h,w⟩
    exact ⟨l,h,by rw [(p l h (xCut n)).1,(p l h (yCut n)).2];exact w⟩

theorem count_law :
    total=3113560 ∧
    (∀ n : Int, available n → ∃! t : K, Hits posX posY n t) ∧
    (∀ t : K, Event t → ∃! n : Int, available n ∧ Hits posX posY n t) ∧
    ∃ f g : K → K, Trace f g ∧ ∀ n t, Hits posX posY n t ↔ Hits f g n t := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro n h
    obtain ⟨t,w⟩ := hit_law n h
    exact ⟨t,w,fun s a => unique_time_law n s t a w⟩
  · intro t e
    obtain ⟨n,u,w⟩ := index_law t e
    exact ⟨n,⟨u,w⟩,fun m h => unique_index_law t m n h.2 w⟩
  · obtain ⟨f,g,h⟩ := trace_law
    exact ⟨f,g,h,transport_law f g h⟩
end MotionEvents
