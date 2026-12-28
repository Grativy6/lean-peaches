import BoxTurn

namespace SameGaps
open SunflowerGaps OneBend

def V : Spot → Spot → Spot → Zed :=
fun o r x => subZ (Dot (Ydiff o r) (negZ (Xdiff o r)) x) (Dot (Ydiff o r) (negZ (Xdiff o r)) o)

def Along : Spot → Spot → Spot → Spot → Prop :=
fun o r s x => either (Segment o r x) (Segment o s x)

def SumLaw : Prop :=
allP (fun a => allP (fun b => allP (fun c => allP (fun p => allP (fun o => allP (fun r => imp (Diamond a b c p)
 (eqZ (addZ (V o r a) (V o r c)) (addZ (V o r b) (V o r p)))))))))

def SideLaw : Prop :=
allP (fun o => allP (fun r => allP (fun s => allP (fun x => imp (Arm o s) (imp (Along o r s x)
  (both (imp (leZ zz (V o r s)) (leZ zz (V o r x)))
        (imp (leZ (V o r s) zz) (leZ (V o r x) zz))))))))

def InjectLaw : Prop :=
allP (fun o => allP (fun r => allP (fun s => allP (fun a => allP (fun b => imp (deny (eqZ (Area o r s) zz))
  (imp (eqZ (V o r a) (V o r b)) (imp (eqZ (V o s a) (V o s b))
   (both (eqZ (xx a) (xx b)) (eqZ (yy a) (yy b))))))))))

def RigidLaw : Prop :=
allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Diamond a b c p) (imp (deny (eqZ (Area a b c) zz)) (deny (Arms a b c p)))))))

def FlatLaw : Prop :=
allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Diamond a b c p) (imp (deny (eqZ (Area a b c) zz)) (deny (Quad noneN a b c p)))))))

theorem sum_law : SumLaw := by
  rintro a b c p o r ⟨x,y⟩
  unfold eqZ addZ at x y
  simp only [eqZ,addZ,V,subZ,Dot,mulZ]
  grind

theorem v_line {o r x : Spot} (h : Segment o r x) : V o r x=0 := by
  have e : Dot (Ydiff o r) (negZ (Xdiff o r)) x=Dot (Ydiff o r) (negZ (Xdiff o r)) o := h.1
  unfold V subZ
  rw [e,Int.sub_self]

theorem view_area (o r x : Spot) : V o r x= -Area o r x := by
  unfold V Area Dot Xdiff Ydiff negZ mulZ addZ subZ
  grind

theorem side_law : SideLaw := by
  intro o r s x arm onL
  rcases onL with h|h
  · rw [v_line h]
    exact ⟨fun _ => Int.le_refl _,fun _ => Int.le_refl _⟩
  let u := Ydiff o r
  let v := negZ (Xdiff o r)
  have flip (a : Spot) : Dot (-u) (-v) a= -Dot u v a := by unfold Dot addZ mulZ;grind
  change (0 ≤ Dot u v s-Dot u v o → 0 ≤ Dot u v x-Dot u v o) ∧
    (Dot u v s-Dot u v o≤0 → Dot u v x-Dot u v o≤0)
  constructor
  · intro y
    have k : Dot u v o ≤ Dot u v x :=
      half_plane_law _ _ _ u v arm h (show Dot u v o≤Dot u v s by grind)
    grind
  · intro y
    have k : Dot (-u) (-v) o ≤ Dot (-u) (-v) x :=
      half_plane_law _ _ _ (-u) (-v) arm h
        (show Dot (-u) (-v) o≤Dot (-u) (-v) s by rw [flip,flip];grind)
    rw [flip,flip] at k
    grind

theorem inject_law : InjectLaw := by
  intro o r s a b n h g
  let u := yy a-yy b
  let v := xx b-xx a
  have step (p : Spot) (e : V o p a=V o p b) : Dot u v o=Dot u v p := by
    unfold u v Dot addZ mulZ
    unfold V Dot Xdiff Ydiff negZ subZ addZ mulZ at e
    grind
  obtain ⟨x,y⟩ := regular (step _ h) (step _ g) n
  unfold u at x
  unfold v at y
  unfold both eqZ
  grind

theorem weight {o r s a b c p : Spot} (hr : Arm o r) (hs : Arm o s)
    (ha : Along o r s a) (hb : Along o r s b) (hc : Along o r s c) (hp : Along o r s p)
    (h : Diamond a b c p) (n : Area a b c≠0) : V o r a+V o r c≠0 := by
  intro zero
  have e : V o r a+V o r c=V o r b+V o r p := sum_law _ _ _ _ _ _ h
  have vanish : V o r a=0 ∧ V o r b=0 ∧ V o r c=0 := by
    have i := side_law _ _ _ _ hs ha
    have j := side_law _ _ _ _ hs hb
    have k := side_law _ _ _ _ hs hc
    have l := side_law _ _ _ _ hs hp
    unfold both imp leZ zz at i j k l
    grind only
  obtain ⟨i,j,k⟩ := vanish
  let u := Ydiff o r
  let v := negZ (Xdiff o r)
  have q (z : Spot) (q0 : V o r z=0) : Dot u v z=Dot u v o := by
    change Dot u v z-Dot u v o=0 at q0
    grind
  obtain ⟨x,y⟩ := regular ((q a i).trans (q b j).symm) ((q a i).trans (q c k).symm) n
  apply hr
  change Norm u v=0
  simp [x,y,Norm,mag,addZ]

theorem sums (a b c d i j k l : Int) (x : a+c=b+d) (y : i+k=j+l)
    (u : a+c≠0) (v : i+k≠0)
    (e : a=0 ∨ i=0) (f : b=0 ∨ j=0) (g : c=0 ∨ k=0) (h : d=0 ∨ l=0) :
    a=b ∧ i=j ∨ b=c ∧ j=k := by omega

theorem rigid_law : RigidLaw := by
  rintro a b c p dia n ⟨o,r,s,f,g,i,j,k,l⟩
  have u := weight f g i j k l dia n
  have v := weight g f (Or.symm i) (Or.symm j) (Or.symm k) (Or.symm l) dia n
  have rank : Area o r s≠0 := by
    intro h
    have z := view_area o r s
    have one (p : Spot) (p0 : Along o r s p) : V o r p=0 := by
      obtain ⟨m1,m2⟩ := side_law _ _ _ _ g p0
      unfold imp leZ zz at m1 m2
      grind only
    exact u (by rw [one a i,one c k];rfl)
  have axis (z : Spot) (q : Along o r s z) : V o r z=0 ∨ V o s z=0 :=
    Or.imp v_line v_line q
  have x := sum_law a b c p o r dia
  have y := sum_law a b c p o s dia
  rcases sums _ _ _ _ _ _ _ _ x y u v (axis a i) (axis b j) (axis c k) (axis p l)
    with ⟨w,t⟩|⟨w,t⟩
  · obtain ⟨h1,h2⟩ := inject_law _ _ _ _ _ rank w t
    apply n
    unfold eqZ at h1 h2
    unfold eqZ Area Xdiff Ydiff mulZ subZ zz
    rw [h1,h2]
    grind
  · obtain ⟨h1,h2⟩ := inject_law _ _ _ _ _ rank w t
    apply n
    unfold eqZ at h1 h2
    unfold eqZ Area Xdiff Ydiff mulZ subZ zz
    rw [h1,h2]
    grind

theorem flat_law : FlatLaw := by
  intro a b c p h n f
  obtain ⟨d,hd,g⟩ := zero_law _ _ _ _ f
  have h0 : Diamond (Stretch d a) (Stretch d b) (Stretch d c) (Stretch d p) := by
    simp only [Diamond,both,eqZ,addZ,Stretch,pt,xx,yy,mulZ] at h ⊢
    grind
  have e : Area (Stretch d a) (Stretch d b) (Stretch d c)=(d:Int)*d*Area a b c := by
    simp only [Area,Xdiff,Ydiff,Stretch,pt,xx,yy,mulZ,subZ]
    grind
  have pos : 0<(d:Int) := Int.ofNat_lt.mpr hd
  have ne : Area (Stretch d a) (Stretch d b) (Stretch d c)≠0 := by
    rw [e]
    exact Int.mul_ne_zero (Int.ne_of_gt (Int.mul_pos pos pos)) n
  exact rigid_law _ _ _ _ h0 ne g

end SameGaps
