import DecideFour

namespace SameGaps
open SunflowerGaps OneBend


def someField (p : Field → Prop) := ∃ xs,p xs

def Live : Zed → Bool :=
fun x => notB (smaller x zz)

def SameZ : Zed → Zed → Bool :=
fun x y => andB (smaller x y) (smaller y x)

def Large : Nat → Spot → Spot → Spot → Bool :=
fun w a b p => notB (smaller (Area a b p) (mulZ (castZ w) (Length1 a b)))

def Refuse : Nat → Spot → Spot → Spot → Spot → Bool :=
fun w a b c p => orB
  (andB (Large w a b p) (andB (Large w b c p) (Large w c a p)))
  (andB (eqb w noneN) (andB (Live (Area a b c))
    (andB (SameZ (addZ (xx a) (xx c)) (addZ (xx b) (xx p)))
          (SameZ (addZ (yy a) (yy c)) (addZ (yy b) (yy p))))))

def Pass : Nat → Field → Bool :=
fun w xs => every xs (fun a => every xs (fun b => every xs (fun c =>
 every xs (fun p => notB (Refuse w a b c p)))))

def AllOf : Nat → Field → Prop :=
fun w xs => allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Seen (inMask xs) a b c p) (Quad w a b c p)))))

def Miss : Nat → Nat → Prop :=
fun w k => someField (fun xs =>
 both (below (lengthOf xs) k) (both (yes (Pass w xs)) (deny (FitsAll w xs))))

def RefusalLaw : Prop :=
allN (fun w => allP (fun a => allP (fun b => allP (fun c => allP (fun p => iffP (yes (Refuse w a b c p)) (Barrier w a b c p))))))

def AlgorithmLaw : Prop :=
allN (fun w => allS (fun xs => iffP (yes (Pass w xs)) (Consistent w xs)))

def EachLaw : Prop :=
allN (fun w => allS (fun xs => iffP (yes (Pass w xs)) (AllOf w xs)))

def ExactlyLaw : Prop :=
allN (fun w => allP (fun a => allP (fun b => allP (fun c => allP (fun p => iffP (yes (Pass w (four a b c p))) (Quad w a b c p))))))

def LittleLaw : Prop :=
allN (fun w => allS (fun xs => imp (below (lengthOf xs) (plus two two)) (iffP (yes (Pass w xs)) (FitsAll w xs))))

def TwoArmsLaw : Prop :=
allN (fun w => allS (fun xs => imp (yes (Scan w noneN xs)) (imp (FitsAll w xs) (below (lengthOf xs) (plus two two)))))

theorem refusal_law : RefusalLaw := by
  intro w a b c p
  simp only [yes,Refuse,Large,Live,eqb,SameZ,smaller,orB,andB,notB,
    decide_eq_true_eq,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    Barrier,Lost,Pos,Deep,Diamond,ltZ,both,either,eqZ,same,iffP]
  grind

theorem active (xs : Field) (a : Spot) : yes (inMask xs a) ↔ a∈xs := by
  simp [yes,inMask]

theorem algorithm_law : AlgorithmLaw := by
  intro w xs
  constructor
  · rintro h a b c p ⟨i,j,k,l⟩ e
    unfold Pass yes every at h
    have f := List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h a ((active _ _).mp i))
        b ((active _ _).mp j)) c ((active _ _).mp k)) p ((active _ _).mp l)
    have g : Refuse w a b c p=true := (refusal_law _ _ _ _ _).mpr e
    rw [g] at f
    contradiction
  · intro h
    unfold Pass every yes
    apply List.all_eq_true.mpr
    intro a i
    apply List.all_eq_true.mpr
    intro b j
    apply List.all_eq_true.mpr
    intro c k
    apply List.all_eq_true.mpr
    intro p l
    have e := h _ _ _ _ ⟨(active _ _).mpr i,(active _ _).mpr j,(active _ _).mpr k,(active _ _).mpr l⟩
    have f : Refuse w a b c p ≠ true := fun g => e ((refusal_law _ _ _ _ _).mp g)
    unfold notB
    cases t : Refuse w a b c p
    · rfl
    · exact False.elim (f t)

theorem each_law : EachLaw := by
  intro w xs
  constructor
  · intro h
    exact fun a b c p => pass_law _ _ a b c p ((algorithm_law _ _).mp h)
  · intro h
    apply (algorithm_law _ _).mpr
    exact fun a b c p e z => block_law _ _ _ _ _ z (h a b c p e)

theorem exactly_law : ExactlyLaw := by
  intro w a b c p
  exact Iff.trans (algorithm_law _ _) (SameGaps.complete_law _ _ _ _ _).symm

theorem little_law : LittleLaw := by
  intro w xs le
  refine ⟨?_,fun h => (algorithm_law _ _).mpr (screen_law _ _ h)⟩
  intro h
  change xs.length≤4 at le
  match xs with
  | [] =>
    obtain ⟨m,f,_⟩ := triple_law w origin origin origin
    exact ⟨m,f,rfl⟩
  | [a] =>
    obtain ⟨m,f,g⟩ := triple_law w a a a
    exact ⟨m,f,by simpa [Admits,every,triple,yes] using g⟩
  | [a,b] =>
    obtain ⟨m,f,g⟩ := triple_law w a b b
    exact ⟨m,f,by simpa [Admits,every,triple,yes] using g⟩
  | [a,b,c] => exact triple_law _ _ _ _
  | [a,b,c,p] => exact (exactly_law _ _ _ _ _).mp h
  | _::_::_::_::_::_ => simp at le

theorem two_arms_law : TwoArmsLaw := by
  rintro w xs scan ⟨m,bend,h⟩
  have u := OneBend.double_law _ _ _ (bound_law _ _ _ scan) _ (extension_law _ _ bend)
  have e : hits xs m=lengthOf xs := by
    unfold hits lengthOf
    rw [List.filter_eq_self.mpr (SunflowerGaps.support_law _ _ |>.mp h)]
  rw [e] at u
  exact u

end SameGaps
