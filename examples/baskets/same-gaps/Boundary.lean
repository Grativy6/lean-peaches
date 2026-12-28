import Sites

namespace SameGaps
open SunflowerGaps OneBend

def Recorded : Spot → Spot → Spot → Spot → Prop :=
fun a b c p => both (member Field62 a)
  (both (member Field62 b) (both (member Field62 c) (member Field62 p)))

def Anchored : Spot → Spot → Spot → Spot → Prop :=
fun a b c p => both (yes (Needle c a p)) (yes (Options c a p b))

def Letter : Spot → Spot → Spot → Spot → Prop :=
fun a b c p => both (yes (SameThree c a p East West Inner)) (member Peaks b)

def OnlyTouch : Spot → Spot → Spot → Spot → Prop :=
fun a b c p => both (Strict a b c p)
  (both (Pixel yesN yesN a b c p) (deny (Slack yesN yesN a b c p)))

def OnListLaw : Prop :=
allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Recorded a b c p) (iffP (Anchored a b c p) (Letter a b c p))))))

def JustLaw : Prop :=
allP (fun a => allP (fun b => allP (fun c => allP (fun p => iffP (OnlyTouch a b c p)
  (either (Anchored a b c p) (either (Anchored b c a p) (Anchored c a b p)))))))

def PreciseLaw : Prop :=
allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Recorded a b c p) (iffP (OnlyTouch a b c p)
  (either (Letter a b c p) (either (Letter b c a p) (Letter c a b p))))))))

def NamedLaw : Prop :=
allP (fun b => allN (fun n => allN (fun d0 => imp (member Peaks b) (imp (positive d0)
 (both (iffP (Pixel n d0 West b East Inner) (below d0 n))
       (iffP (Slack n d0 West b East Inner) (deny (below n d0))))))))

def CountLaw : Prop :=
same (hits Field62 (Options East West Inner)) twentyThree

def BoundaryLaw : Prop :=
both (member Field62 West) (both (member Field62 East) (member Field62 Inner))

theorem pair_id (a b : Spot) : yes (SamePoint a b) ↔ a=b := by
  simp only [yes,SamePoint,SameZ,smaller,andB,Bool.and_eq_true,xx,yy]
  grind only

theorem triple_id (c a p i j k : Spot) :
    yes (SameThree c a p i j k) ↔ c=i ∧ a=j ∧ p=k := by
  change (SamePoint c i && (SamePoint a j && SamePoint p k))=true ↔ _
  simp only [Bool.and_eq_true]
  exact and_congr (pair_id _ _) (and_congr (pair_id _ _) (pair_id _ _))

theorem needle_list {c a p : Spot} (i : member Field62 c) (j : member Field62 a)
    (k : member Field62 p) (e : yes (Needle c a p)) :
    yes (SameThree c a p East West Inner) ∨ yes (SameThree c a p DecoyC DecoyA DecoyP) := by
  have all := needles_law
  unfold NeedlesLaw yes AllNeedles every at all
  change c∈Field62 at i
  change a∈Field62 at j
  change p∈Field62 at k
  have f := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp all _ i) _ j) _ k
  unfold orB notB at f
  change Needle c a p=true at e
  simp only [e,Bool.not_true,Bool.false_or,Bool.or_eq_true] at f
  exact f

theorem option_list {b : Spot} (h : member Field62 b) :
    yes (Options East West Inner b) ↔ member Peaks b := by
  have f := (SunflowerGaps.support_law _ _).mp list_law.1 b h
  have e : yes (Options East West Inner b) ↔ yes (inMask Peaks b) := by
    simp only [yes,orB,andB,notB] at f ⊢
    cases x : Options East West Inner b <;> cases y : inMask Peaks b <;>
      simp only [x,y] at f <;> try rfl
    all_goals contradiction
  exact e.trans (active _ _)

theorem on_list_law : OnListLaw := by
  rintro a b c p ⟨i,j,k,l⟩
  constructor
  · rintro ⟨x,y⟩
    rcases needle_list k i l x with z|z
    · obtain ⟨rfl,rfl,rfl⟩ := (triple_id _ _ _ _ _ _).mp z
      exact ⟨z,(option_list j).mp y⟩
    · obtain ⟨rfl,rfl,rfl⟩ := (triple_id _ _ _ _ _ _).mp z
      have g := (SunflowerGaps.support_law _ _).mp mask_law _ j
      change Options DecoyC DecoyA DecoyP b=true at y
      change (!Options DecoyC DecoyA DecoyP b)=true at g
      rw [y] at g
      contradiction
  · rintro ⟨z,t⟩
    obtain ⟨rfl,rfl,rfl⟩ := (triple_id _ _ _ _ _ _).mp z
    exact ⟨enough_law.1,(option_list j).mpr t⟩

theorem anchored_iff (a b c p : Spot) :
    Anchored a b c p ↔ Strict a b c p ∧
      Length1 a b≤Area a b p ∧ Length1 b c≤Area b c p ∧ Length1 c a=Area c a p := by
  simp only [Anchored,Strict,both,ltZ,zz,yes,Needle,Keep,Options,Live,SameZ,notB,andB,
    Bool.and_eq_true,Bool.not_eq_true',smaller,decide_eq_true_eq]
  grind only

theorem just_law : JustLaw := by
  intro a b c p
  have cost := SameGaps.price_law 1 1 a b c p (Nat.succ_pos _)
  have margin := margin_law 1 1 a b c p (Nat.succ_pos _)
  simp only [OnlyTouch,both,either,iffP,deny,yesN,anchored_iff]
  constructor
  · rintro ⟨s,h,k⟩
    obtain f := (cost s).mp h
    have g := fun l => k ((margin s).mpr l)
    simp only [Rate,Cheaper,leZ,ltZ,castZ,mulZ,either,Int.natCast_one,Int.one_mul] at f g
    unfold Strict both at *
    grind only
  · intro j
    have s : Strict a b c p := by unfold Strict both at *;grind only
    refine ⟨s,(cost s).mpr ?_,fun h => ?_⟩
    · simp only [Rate,leZ,castZ,mulZ,either,Int.natCast_one,Int.one_mul]
      grind only
    · have l := (margin s).mp h
      simp only [Cheaper,ltZ,castZ,mulZ,either,Int.natCast_one,Int.one_mul] at l
      grind only

theorem precise_law : PreciseLaw := by
  intro a b c p h
  have g : Recorded b c a p := ⟨h.2.1,h.2.2.1,h.1,h.2.2.2⟩
  have k : Recorded c a b p := ⟨h.2.2.1,h.1,h.2.1,h.2.2.2⟩
  have e : OnlyTouch a b c p ↔ _ := just_law a b c p
  exact e.trans (or_congr (on_list_law _ _ _ _ h)
    (or_congr (on_list_law _ _ _ _ g) (on_list_law _ _ _ _ k)))

theorem count_law : CountLaw := by rfl

theorem boundary_law : BoundaryLaw := by
  exact ⟨(active _ _).mp rfl,(active _ _).mp rfl,(active _ _).mp rfl⟩

theorem named_law : NamedLaw := by
  intro b n d hb hd
  obtain ⟨i,j,k⟩ := boundary_law
  have l := (SunflowerGaps.support_law _ _).mp list_law.2.1 _ hb
  have h := (on_list_law West b East Inner ⟨i,(active _ _).mp l,j,k⟩).mpr
    ⟨(triple_id _ _ _ _ _ _).mpr ⟨rfl,rfl,rfl⟩,hb⟩
  obtain ⟨s,x,y,z⟩ := (anchored_iff _ _ _ _).mp h
  have pp : 0<Area East West Inner := s.2.2
  have choose (a c : Spot) (pos : 0<Area a c Inner)
      (le : Length1 a c≤Area a c Inner) :
      (Rate n d a c Inner → d≤n) ∧ (Cheaper n d a c Inner → d<n) := by
    have f := Int.mul_le_mul_of_nonneg_left le (Int.natCast_nonneg n)
    constructor
    · intro r
      exact Int.ofNat_le.mp (Int.le_of_mul_le_mul_right
        (Int.le_trans r f) pos)
    · have tight (e : Cheaper n d a c Inner) : d<n :=
        Int.ofNat_lt.mp (Int.lt_of_mul_lt_mul_right (Int.lt_of_lt_of_le e f) (Int.le_of_lt pos))
      exact tight
  have f := choose West b s.1 x
  have g := choose b East s.2.1 y
  have l0 := choose East West pp (Int.le_of_eq z)
  constructor
  · constructor
    · intro q
      rcases (price_law _ _ _ _ _ _ hd s).mp q with u|u|u
      · exact f.1 u
      · exact g.1 u
      · exact l0.1 u
    · intro q
      apply (price_law _ _ _ _ _ _ hd s).mpr
      refine Or.inr (Or.inr ?_)
      unfold Rate mulZ castZ leZ
      rw [z]
      exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr q) (Int.le_of_lt pp)
  · constructor
    · intro q
      rcases (margin_law _ _ _ _ _ _ hd s).mp q with u|u|u
      · exact Nat.not_le_of_gt (f.2 u)
      · exact Nat.not_le_of_gt (g.2 u)
      · exact Nat.not_le_of_gt (l0.2 u)
    · intro q
      apply (margin_law _ _ _ _ _ _ hd s).mpr
      refine Or.inr (Or.inr ?_)
      unfold Cheaper mulZ castZ ltZ
      rw [z]
      exact Int.mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr (Nat.lt_of_not_ge q)) pp

end SameGaps
