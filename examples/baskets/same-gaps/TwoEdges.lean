import Threshold

namespace SameGaps
open SunflowerGaps OneBend

def Ray : Zed → Zed → Spot → Spot → Spot → Prop :=
fun h i o a b => both (ltZ zz h) (both (leZ zz i)
  (both (eqZ (mulZ h (Xdiff a o)) (mulZ i (Xdiff b a)))
        (eqZ (mulZ h (Ydiff a o)) (mulZ i (Ydiff b a)))))

def FarPoint : Zed → Zed → Spot → Spot → Spot :=
fun h i a b => pt (addZ (mulZ h (xx a)) (mulZ i (Xdiff b a)))
 (addZ (mulZ h (yy a)) (mulZ i (Ydiff b a)))

def Pos : Spot → Spot → Spot → Prop :=
fun a b c => ltZ zz (Area a b c)

def Around : Spot → Spot → Spot → Spot → Prop :=
fun a b c p => both (Pos a b c) (both (Pos a b p)
  (both (Pos c p a) (Pos c p b)))

def Diamond : Spot → Spot → Spot → Spot → Prop :=
fun a b c p => both (eqZ (addZ (xx a) (xx c)) (addZ (xx b) (xx p)))
   (eqZ (addZ (yy a) (yy c)) (addZ (yy b) (yy p)))

def RayLaw : Prop :=
allZ (fun h => allZ (fun i => allP (fun o => allP (fun a => allP (fun b => imp (Ray h i o a b) (Segment o b a))))))

def PairLaw : Prop :=
allZ (fun h => allZ (fun i => allZ (fun j => allZ (fun l => allP (fun o => allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Ray h i o a b) (imp (Ray j l o c p) (Arms a b c p)))))))))))

def PivotLaw : Prop :=
allZ (fun h => allZ (fun i => allP (fun a => allP (fun b => imp (ltZ zz h) (imp (leZ zz i)
 (Ray h i (FarPoint h i a b) (Stretch h a) (Stretch h b)))))))

def EdgesLaw : Prop :=
allN (fun w => allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Around a b c p)
  (imp (ltZ (Area a b p) (Area a b c)) (Quad w a b c p)))))))

def SupportLaw : Prop :=
allN (fun w => allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Around a b c p)
  (imp (deny (eqZ (Area a b c) (Area a b p))) (Quad w a b c p)))))))

theorem bound_along (h i o a b : Int) (pos : 0<h) (nn : 0≤i)
    (e : h*(o-a)=i*(a-b)) : inRange o b a := by
  change o≤a ∧ a≤b ∨ b≤a ∧ a≤o
  rcases Int.le_total b a with j|j
  · have x := Int.mul_nonneg nn (show 0≤a-b by omega)
    have z : 0≤o-a := Int.le_of_mul_le_mul_left (by rw [Int.mul_zero,e];exact x) pos
    omega
  · have x := Int.mul_nonpos_of_nonneg_of_nonpos nn (show a-b≤0 by omega)
    have z : o-a≤0 := Int.le_of_mul_le_mul_left (by rw [Int.mul_zero,e];exact x) pos
    omega

theorem ray_law : RayLaw := by
  rintro h i o a b ⟨pos,nn,x,y⟩
  simp only [eqZ,mulZ,Xdiff,Ydiff,subZ] at x y
  refine ⟨(move_dot _ _ _).mpr ?_,bound_along _ _ _ _ _ pos nn x,bound_along _ _ _ _ _ pos nn y⟩
  have eq : h*Area o b a=0 := by
    have f := congrArg (fun z => z*(yy a-yy b)) x
    have g := congrArg (fun z => z*(xx a-xx b)) y
    unfold Area Xdiff Ydiff mulZ subZ
    grind
  exact (Int.mul_eq_zero.mp eq).resolve_left (Int.ne_of_gt pos)

theorem ray_segment {h i o a b} (e : Ray h i o a b) :
    ∃ t, Arm o t ∧ Segment o t a ∧ Segment o t b := by
  have u := ray_law _ _ _ _ _ e
  by_cases g : o=b
  · subst b
    obtain ⟨t,f,l,r⟩ := join_two o a
    exact ⟨t,f,r,l⟩
  exact ⟨b,peg g,u,ends _ _⟩

theorem pair_law : PairLaw := by
  intro h i j l o a b c p x y
  obtain ⟨r,hr,f,g⟩ := ray_segment x
  obtain ⟨s,hs,k,u⟩ := ray_segment y
  exact ⟨o,r,s,hr,hs,Or.inl f,Or.inl g,Or.inr k,Or.inr u⟩

theorem pivot_law : PivotLaw := by
  intro h i a b pos nn
  refine ⟨pos,nn,?_,?_⟩ <;>
    simp only [eqZ,FarPoint,Stretch,Xdiff,Ydiff,xx,yy,pt,addZ,subZ,mulZ] <;> grind

theorem flip_area (a b c : Spot) : Area a b c = -Area b a c := by
  unfold Area Xdiff Ydiff subZ mulZ
  grind

theorem opposite (a b c p : Spot) :
    Area a b c - Area a b p=Area c p b-Area c p a := by
  unfold Area Xdiff Ydiff subZ mulZ
  grind

theorem crosspoint (a b c p : Spot) (h : Int)
    (e : h=Area a b c-Area a b p) :
    FarPoint h (Area c p a) a b = FarPoint h (Area a b p) p c := by
  rw [e]
  apply Prod.ext <;>
    simp only [FarPoint,Area,Xdiff,Ydiff,pt,xx,yy,mulZ,subZ,addZ] <;> grind

theorem edges_law : EdgesLaw := by
  rintro w a b c p ⟨_,g,t,_⟩ lt
  let d := (Area a b c-Area a b p).toNat
  change Area a b p < Area a b c at lt
  have pos : positive d := by unfold d positive;grind
  have eq : (d:Int)=Area a b c-Area a b p := Int.toNat_of_nonneg (by grind)
  have hp : 0<(d:Int) := Int.ofNat_lt.mpr pos
  have f := pivot_law (d:Int) (Area c p a) a b hp (Int.le_of_lt t)
  have r := pivot_law (d:Int) (Area a b p) p c hp (Int.le_of_lt g)
  rw [←crosspoint _ _ _ _ _ eq] at r
  apply repeat_law
  exact (capture_law _ _ _ _ _).mpr ⟨d,_,_,_,_,pos,in_cell _ _ _,in_cell _ _ _,
      in_cell _ _ _,in_cell _ _ _,pair_law _ _ _ _ _ _ _ _ _ f r⟩

theorem support_law : SupportLaw := by
  intro w a b c p h ne
  change Area a b c≠Area a b p at ne
  by_cases pos : Area a b p < Area a b c
  · exact edges_law _ _ _ _ _ h pos
  have e : Area c p b < Area c p a := by have := opposite a b c p;grind
  have g : Around c p a b := ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩
  exact (cycle_law _ _ _ _ _).mp ((cycle_law _ _ _ _ _).mp (edges_law w c p a b g e))

end SameGaps
