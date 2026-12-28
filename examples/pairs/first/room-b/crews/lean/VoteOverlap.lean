import Geometry
import Seventeen
open Finset CleanPeaches.OverlapBits CleanPeaches.SeparateReports CleanPeaches.Seventeen
noncomputable section

namespace VoteOverlap

def ltN (a b : Nat) := a < b
def leN (a b : Nat) := a ≤ b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def allN (f : Nat → Prop) := ∀ i, f i
def askAll := Chorus.Geometry.OneRound
def codes (b : Nat) := 2 ^ b
def binom := Nat.choose
def report (k b c : Nat) := fits A k k b c
def pooled (k b : Nat) := fitsAt (totals A) (common A) (k,k) b

def PanelLaw : Prop :=
allN (fun n => allN (fun k => allN (fun r => allN (fun b =>
 implies (leN k r) (implies (ltN r n) (iffP (askAll n k r b) (leN (binom n k) (codes b))))))))

def SidesLaw : Prop :=
allN (fun b => allN (fun c =>
 iffP (report 8 b c) (both (leN 15 b) (leN 15 c))))

def JointLaw : Prop :=
allN (fun b => iffP (pooled 8 b) (leN 4 b))

def NearLaw : Prop :=
allN (fun b => allN (fun c =>
 iffP (report 16 b c) (both (leN 5 b) (leN 5 c))))

def NarrowLaw : Prop :=
allN (fun b => iffP (pooled 16 b) (leN 1 b))

def EqualLaw : Prop :=
allN (fun k => implies (ltN k 17) (allN (fun b => allN (fun c =>
 iffP (report k b c) (both (askAll 17 k k b) (askAll 17 k k c))))))

theorem panel_law : PanelLaw := by
  intro n k r b lo hi
  exact Chorus.Geometry.round_price lo hi b

theorem sides_law : SidesLaw := by
  exact CleanPeaches.Seventeen.sides_eight

theorem joint_law : JointLaw := by
  exact CleanPeaches.Seventeen.joint_eight

theorem near_law : NearLaw := by
  exact CleanPeaches.Seventeen.sides_sixteen

theorem narrow_law : NarrowLaw := by
  exact CleanPeaches.Seventeen.joint_sixteen

theorem equal_law : EqualLaw := by
  intro k hi b c
  unfold iffP report both askAll
  have h : k < 17 := hi
  rw [Chorus.Geometry.round_price le_rfl h, Chorus.Geometry.round_price le_rfl h]
  by_cases z : k = 0
  · subst k
    simp only [Nat.choose_zero_right]
    refine iff_of_true ?_ ⟨Nat.one_le_pow b 2 (by decide), Nat.one_le_pow c 2 (by decide)⟩
    refine ⟨fun _ => ⟨0,by positivity⟩, fun _ => ⟨0,by positivity⟩, ?_⟩
    apply (CleanPeaches.CorpusReceipt.decodes_iff ..).mpr
    rintro ⟨s,t⟩ ⟨u,v⟩ _ _
    have empty (x : CleanPeaches.SeparateReports.Pick A 0) : x.val = ∅ :=
      Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp x.property).2
    simp [empty]
  have hk : k < #A := by simpa [A] using h
  rw [fits_iff (by omega) hk (by omega) hk, Nat.clog_le_iff_le_pow (by decide : 1<2),
    Nat.clog_le_iff_le_pow (by decide : 1<2)]
  simp [A]

end VoteOverlap
