import FlatFour

namespace SameGaps
open SunflowerGaps OneBend

def Barrier : Nat → Spot → Spot → Spot → Spot → Prop :=
fun w a b c p => either (Deep w a b c p)
  (both (same w noneN) (both (Pos a b c) (Diamond a b c p)))

def Free : Nat → Mask → Prop :=
fun w m => allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Seen m a b c p) (deny (Barrier w a b c p))))))

def Consistent : Nat → Field → Prop :=
fun w l => Free w (inMask l)

def BlockLaw : Prop :=
allN (fun w => allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Barrier w a b c p) (deny (Quad w a b c p)))))))

def LocalLaw : Prop :=
allN (fun w => allM (fun m => imp (Bend w m) (Free w m)))

def InnerLaw : Prop :=
allN (fun w => allM (fun m => allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Free w m) (imp (Seen m a b c p) (imp (Strict a b c p) (Quad w a b c p)))))))))

def OuterLaw : Prop :=
allN (fun w => allM (fun m => allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Free w m) (imp (Seen m a b c p) (imp (Around a b c p) (Quad w a b c p)))))))))

def PassLaw : Prop :=
allN (fun w => allM (fun m => allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Free w m) (imp (Seen m a b c p) (Quad w a b c p))))))))

def CompleteLaw : Prop :=
allN (fun w => allP (fun a => allP (fun b => allP (fun c => allP (fun p => iffP (Quad w a b c p) (Consistent w (four a b c p)))))))

def ScreenLaw : Prop :=
allN (fun w => allS (fun xs => imp (FitsAll w xs) (Consistent w xs)))

theorem block_law : BlockLaw := by
  rintro w a b c p (g|⟨h,u,v⟩)
  · exact no_law _ _ _ _ _ g
  · change w=0 at h
    subst w
    exact flat_law _ _ _ _ v (Int.ne_of_gt u)

theorem local_law : LocalLaw := by
  intro w m h a b c p e
  exact fun g => block_law _ _ _ _ _ g ⟨m,h,(seeing_law _ _ _ _ _).mpr e⟩

theorem inner_law : InnerLaw := by
  intro w m a b c p h e f
  apply (threshold_law _ _ _ _ _ f).mpr
  by_cases x : Across w a b p
  · exact Or.inl x
  by_cases y : Across w b c p
  · exact Or.inr (Or.inl y)
  by_cases z : Across w c a p
  · exact Or.inr (Or.inr z)
  unfold Across leZ at x y z
  exact False.elim (h _ _ _ _ e (Or.inl
    ⟨Int.lt_of_not_ge x,Int.lt_of_not_ge y,Int.lt_of_not_ge z⟩))

theorem outer_law : OuterLaw := by
  intro w m a b c p h e f
  rcases round_law w _ _ _ _ f with g|⟨z,d⟩
  · exact g
  · exact False.elim (h _ _ _ _ e (Or.inr ⟨z,f.1,d⟩))

theorem inside_first {w a b c p} (q : Quad w p b c a) : Quad w a b c p :=
  (rotate_law _ _ _ _ _).mpr ((cycle_law _ _ _ _ _).mp q)

theorem opposite_first {w a b c p} (q : Quad w a p b c) : Quad w a b c p :=
  inside_first ((cycle_law _ _ _ _ _).mp q)

theorem mixed {w m a b c p} (h : Free w m) (e : Seen m a b c p)
    (tr : 0<Area a b c) (x : Area a b p<0) (y : 0<Area b c p) : Quad w a b c p := by
  have n : 0<Area p b a := by
    have f := rotate_area a b p
    have u := flip_area p b a
    grind only
  have f : 0<Area b c a := by rw [←rotate_area a b c];exact tr
  have k : Area c p a= -Area c a p := by
    have u := rotate_area c p a
    have v := rotate_area c a p
    have l := flip_area p a c
    grind only
  obtain ⟨r,s,t,j⟩ := e
  by_cases z : Area c a p<0
  · apply inside_first
    exact inner_law w m p b c a h ⟨j,s,t,r⟩
      ⟨n,f,show 0<Area c p a by grind only⟩
  by_cases q : Area c a p=0
  · have g := repeat_law _ _ _ _ _ (collinear_law w c a p b q)
    exact (rotate_law _ _ _ _ _).mp g
  apply opposite_first
  have pos : 0<Area a p b := by
    have u := rotate_area a p b
    grind only
  have u : 0<Area a p c := by rw [←rotate_area c a p];grind only
  exact outer_law w m a p b c h ⟨r,j,s,t⟩ ⟨pos,u,f,y⟩

theorem oriented {w m a b c p} (h : Free w m) (e : Seen m a b c p)
    (tr : 0<Area a b c) : Quad w a b c p := by
  have f := sum_area a b c p
  have t := rotate_area a b c
  have z := rotate_area b c a
  have choice :
      Area a b p=0 ∨ Area b c p=0 ∨ Area c a p=0 ∨
      (0<Area a b p ∧ 0<Area b c p ∧ 0<Area c a p) ∨
      (Area a b p<0 ∧ 0<Area b c p) ∨ (Area b c p<0 ∧ 0<Area c a p) ∨
      (Area c a p<0 ∧ 0<Area a b p) := by grind only
  rcases choice with d|d|d|d|d|d|d
  · exact repeat_law _ _ _ _ _ (collinear_law _ _ _ _ _ d)
  · exact (rotate_law _ _ _ _ _).mpr (repeat_law _ _ _ _ _ (collinear_law _ _ _ _ _ d))
  · exact (rotate_law _ _ _ _ _).mp (repeat_law _ _ _ _ _ (collinear_law _ _ _ _ _ d))
  · exact inner_law _ _ _ _ _ _ h e d
  · exact mixed h e tr d.1 d.2
  · exact (rotate_law _ _ _ _ _).mpr (mixed h
      ⟨e.2.1,e.2.2.1,e.1,e.2.2.2⟩ (by grind) d.1 d.2)
  · exact (rotate_law _ _ _ _ _).mp (mixed h
      ⟨e.2.2.1,e.1,e.2.1,e.2.2.2⟩ (by grind) d.1 d.2)

theorem pass_law : PassLaw := by
  intro w m a b c p h e
  by_cases q : Area a b c=0
  · exact collinear_law _ _ _ _ _ q
  by_cases t : 0<Area a b c
  · exact oriented h e t
  have s : 0<Area b a c := by have := flip_area a b c;grind only
  exact (swap_law _ _ _ _ _).mpr (oriented h ⟨e.2.1,e.1,e.2.2⟩ s)

theorem screen_law : ScreenLaw := by
  rintro w xs ⟨m,h,k⟩ a b c p ⟨i,j,l,s⟩
  have good : ∀ t,yes (inMask xs t) → yes (m t) := by
    intro t mem
    have v : t∈xs := of_decide_eq_true (show decide (t∈xs)=true from mem)
    exact (SunflowerGaps.support_law _ _).mp k _ v
  exact local_law _ _ h a b c p ⟨good _ i,good _ j,good _ l,good _ s⟩

theorem complete_law : CompleteLaw := by
  intro w a b c p
  refine ⟨screen_law _ _,?_⟩
  intro h
  exact pass_law _ _ _ _ _ _ h (by simp [Seen,both,inMask,four,yes])

end SameGaps
