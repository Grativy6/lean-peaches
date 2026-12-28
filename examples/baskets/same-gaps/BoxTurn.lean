import TwoEdges

namespace SameGaps
open SunflowerGaps OneBend

def FlexLaw : Prop :=
allN (fun w => allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (positive w) (imp (Diamond a b c p) (Quad w a b c p)))))))

def CloseLaw : Prop :=
allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Pos a b c) (imp (eqZ (Area a b c) (Area a b p))
  (imp (eqZ (Area b c p) (Area b c a)) (Diamond a b c p)))))))

def RoundLaw : Prop :=
allN (fun w => allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Around a b c p) (either (Quad w a b c p)
  (both (same w noneN) (Diamond a b c p))))))))

theorem safe_scale (p : Int) (w : Nat) (n : Int) (k : 0<w) (h : 2*mag p≤n)
    (hn : n=(n.toNat:Int)) : mag (double p) ≤ castZ (prod w n.toNat) := by
  have e : mag (double p)≤2*mag p := by
    unfold mag double
    rw [Int.two_mul,←Int.natCast_add]
    exact Int.ofNat_le.mpr (Int.natAbs_add_le p p)
  have lo : n.toNat ≤ w*n.toNat := by
    have y := Nat.mul_le_mul_right n.toNat k
    rwa [Nat.one_mul] at y
  exact Int.le_trans e (Int.le_trans h (Int.le_trans (Int.le_of_eq hn) (Int.ofNat_le.mpr lo)))

theorem flex_law : FlexLaw := by
  rintro w a b c p pos ⟨x,y⟩
  let n := 2*Length1 a p+1
  have u : 0≤mag (Xdiff a p) := Int.natCast_nonneg _
  have v : 0≤mag (Ydiff a p) := Int.natCast_nonneg _
  have hn : 0<n := by unfold n Length1 Norm addZ;grind
  have e : n=(n.toNat:Int) := (Int.toNat_of_nonneg (Int.le_of_lt hn)).symm
  have g : positive n.toNat := by unfold positive;grind
  let r := Slide n (Xdiff a p) (Ydiff a p) a
  have ha : Cell w n.toNat a r := by
    have f : r=Slide n.toNat (Xdiff a p) (Ydiff a p) a := by unfold r;rw [←e]
    rw [f]
    apply offset_law
    · exact safe_scale _ w n pos (by unfold n Length1 Norm addZ;grind) e
    · exact safe_scale _ w n pos (by unfold n Length1 Norm addZ;grind) e
  have hh (t : Spot) : Cell w n.toNat t (Stretch n t) := by
    have f := in_cell w n.toNat t
    rw [←e] at f
    exact f
  let o := FarPoint 1 (n-1) (Stretch n p) (Stretch n c)
  have l : 0≤n-1 := by grind
  have s : Ray 1 (n-1) o r (Stretch n b) := by
    unfold eqZ addZ at x y
    refine ⟨show (0:Int)<1 by decide,l,?_,?_⟩ <;>
      simp only [eqZ,Xdiff,Ydiff,o,r,FarPoint,Slide,Stretch,Nudge,pt,xx,yy,subZ,addZ,mulZ] at * <;> grind
  have t : Ray 1 (n-1) o (Stretch n p) (Stretch n c) := by
    have f := pivot_law 1 (n-1) (Stretch n p) (Stretch n c) (show (0:Int)<1 by decide) l
    have unit (q : Spot) : Stretch 1 q=q := by simp [Stretch,pt,xx,yy,mulZ]
    rw [unit,unit] at f
    exact f
  apply repeat_law
  exact (capture_law _ _ _ _ _).mpr ⟨_,_,_,_,_,g,ha,hh b,hh p,hh c,pair_law _ _ _ _ _ _ _ _ _ s t⟩

theorem close_law : CloseLaw := by
  intro a b c p pos e f
  let u := yy a+yy c-yy b-yy p
  let v := xx b+xx p-xx a-xx c
  have h : Dot u v a=Dot u v b := by
    unfold u v Dot addZ mulZ
    unfold eqZ Area Xdiff Ydiff subZ mulZ at e
    grind
  have g : Dot u v b=Dot u v c := by
    unfold u v Dot addZ mulZ
    unfold eqZ Area Xdiff Ydiff subZ mulZ at f
    grind
  obtain ⟨x,y⟩ := regular h (h.trans g) (Int.ne_of_gt pos)
  unfold u at x
  unfold v at y
  unfold Diamond both eqZ addZ
  grind

theorem round_law : RoundLaw := by
  intro w a b c p h
  by_cases e : Area a b c=Area a b p
  · have u : Around b c p a :=
      ⟨by unfold Pos;rw [rotate_area b c p];exact h.2.2.2,
        by unfold Pos;rw [←rotate_area a b c];exact h.1,
        by unfold Pos;rw [rotate_area p a b];exact h.2.1,
        by unfold Pos;rw [←rotate_area c p a];exact h.2.2.1⟩
    by_cases f : Area b c p=Area b c a
    · have l := close_law _ _ _ _ h.1 e f
      cases w
      · exact Or.inr ⟨rfl,l⟩
      · exact Or.inl (flex_law _ _ _ _ _ (Nat.succ_pos _) l)
    · exact Or.inl ((cycle_law _ _ _ _ _).mpr (SameGaps.support_law _ _ _ _ _ u f))
  · exact Or.inl (SameGaps.support_law _ _ _ _ _ h e)

end SameGaps
