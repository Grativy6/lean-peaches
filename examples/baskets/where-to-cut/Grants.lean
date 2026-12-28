import Seal
import Quotes
namespace Parcel
open RunNames Retired OneStep

def reserve (r : Frame) := Works 7 r 0 0 1
def thirty := 30
def fifteenQuotes := conflict 15 15 (LineItems.Demo 14)

def FixedLaw : Prop :=
Price reserve fifteen

def RecoverLaw : Prop :=
allMap (fun tag => iffP (knows reserve reserve thirty tag) (Reads tag))

def RecordLaw : Prop :=
allN (fun m => allN (fun b => iffP (possible reserve reserve m (power b))
  (leN (Spaces m fifteen fifteen) (power b))))

def TransferLaw : Prop :=
allN (fun m => allMap (fun tag =>
  iffP (knows reserve reserve m tag) (knows fifteenQuotes fifteenQuotes m tag)))

def BreakLaw : Prop :=
both (possible reserve reserve thirty two)
   (both (deny (possible reserve reserve (successor thirty) two))
     (possible reserve reserve (successor thirty) three))

theorem fixed_law : FixedLaw := by
  refine ⟨show 1 ≤ 15 by decide,?_,⟨empty,?_⟩,tray,rfl,two_safe.1⟩
  · exact fun r h => (seven_law r.length).mp ⟨r,Nat.le_refl _,h⟩
  · intro xs ys stays ok
    apply (uniform_law 7 ys 0 0 1).mpr
    intro s
    obtain ⟨x,mem,d⟩ := ((uniform_law 7 xs 0 0 1).mp ok) s
    refine ⟨x,?_,d⟩
    rcases List.mem_cons.mp mem with e|t
    · exact List.mem_cons.mpr (Or.inl e)
    · exact List.mem_cons.mpr (stays x t)

theorem recover_law : RecoverLaw := by
  intro tag
  constructor
  · intro knowsTag
    apply (seal_law tag).mpr
    have split := (tag_law _ _ _ _ _ fixed_law fixed_law 30 tag).mp knowsTag
    intro i range same
    exact Eq.symm (split 15 i ⟨Nat.le_refl 15,Nat.le_refl 30⟩ range (Eq.symm same))
  · intro reads
    have h := (seal_law tag).mp reads
    apply (tag_law _ _ _ _ _ fixed_law fixed_law 30 tag).mpr
    rintro i j ⟨lo,hi⟩ cap same
    change 15≤i at lo
    change i+15≤30 at hi
    have eq : i=15 := by omega
    subst i
    exact Eq.symm (h j cap (Eq.symm same))

theorem record_law : RecordLaw := fun m bits => width_law _ _ _ _ _ fixed_law fixed_law m bits

theorem transfer_law : TransferLaw := by
  intro m tag
  have p : Price fifteenQuotes 15 :=
    minimum_law 15 15 14 _ _ (dedicated_law 14 15 (Nat.lt_succ_self 14))
  exact (tag_law _ _ _ _ _ fixed_law fixed_law m tag).trans
    (tag_law _ _ _ _ _ p p m tag).symm

theorem break_law : BreakLaw := by
  have h := stamp_law _ _ _ _ _ fixed_law fixed_law
  exact ⟨(h 30 2).mpr (Nat.le_refl 2),
    fun bad => Nat.not_succ_le_self 2 ((h 31 2).mp bad),(h 31 3).mpr (Nat.le_refl 3)⟩
end Parcel
