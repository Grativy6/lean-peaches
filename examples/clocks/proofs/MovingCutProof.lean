import MovingCut
import CollatzMarks.MovingCut.Exit
import CleanPeaches.Translation.Permits

/-! Interpret the portable reader on checkpoint targets. Two
ordinary examples suffice to decide whether a remainder settles
the question over all of its checkpoint lifts. -/
namespace MovingCutProof
open MovingCutDemo CollatzMarks Across CleanPeaches.Layer
variable {f s h n y : ℕ}

theorem probe_tree (f s h y : ℕ) :
    probe f s h y = (search f s h y).read 0 := by
  induction f generalizing s h y with
  | zero => rfl
  | succ f ih =>
    rw [probe,search]
    split
    · rfl
    split
    · rfl
    split
    · rfl
    by_cases tag : y%3=2
    · rw [if_pos tag,Tree.both,Tree.read,if_pos (by decide : 0%3=0),ih,ih]
      simp [tag,Across.branch]
    simp [tag,ih]

theorem valid (len : s+f=20) (price : h ≤ 12) (y : ℕ) :
    probe f s h y=true ↔ Reach s h y := by
  rw [probe_tree,sound len price,value,Nat.mul_zero,Nat.add_zero]

theorem at_zero (mark : n%12=5) : MovingCutDemo.direct n=true ↔ MovingCut.By n 0 := by
  rw [MovingCutDemo.direct,valid (by decide) (by decide),MovingCut.zero,reach_root mark]

theorem at_one (mark : n%12=5) : one n=true ↔ MovingCut.By n 1 := by
  rw [one,MovingCutDemo.direct,Bool.or_eq_true,Bool.or_eq_true,
    valid (by decide) (by decide),valid (by decide) (by decide),valid (by decide) (by decide),
    MovingCut.one mark,MovingCut.One]

theorem at_two (mark : n%12=5) : one n=true ↔ MovingCut.By n 2 := by
  rw [MovingCut.two mark,at_one mark]

theorem at_three (mark : n%12=5) : three n=true ↔ MovingCut.By n 3 := by
  let q := n/12
  have eq : n=5+12*q := by unfold q; omega
  rw [three,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,
    at_one mark,MovingCut.one mark,valid (by decide) (by decide),valid (by decide) (by decide)]
  have last := MovingCut.three q
  rw [←eq,MovingCut.Extra] at last
  rw [last,show n-1=4+12*q by omega,show (n-2)/3=4*q+1 by omega]
  exact or_congr Iff.rfl (and_congr (by omega) Iff.rfl)

abbrev Target := { n : ℕ // n%12=5 }
def record (x : Target) := x.val%1594323
def twin (x : Target) : Target := ⟨other x.val,by have := x.property; unfold other; omega⟩
def hit (x : Target) := three x.val

theorem same (x : Target) : record (twin x)=record x := by
  change (x.val+4*3^14)%1594323=x.val%1594323
  rw [show (4:ℕ)*3^14=1594323*12 by decide,Nat.add_mul_mod_self_left]

theorem two_options {x y : Target} (h : record y = record x) :
    hit y=hit x ∨ hit y=hit (twin x) := by
  have choose : y.val%8=x.val%8 ∨ y.val%8=(twin x).val%8 := by
    have := x.property
    have mark := y.property
    change y.val%8=x.val%8 ∨ y.val%8=(x.val+4*3^14)%8
    rw [Nat.add_mod,show (4:ℕ)*3^14%8=4 by decide]
    have low : x.val%8=1 ∨ x.val%8=5 := by omega
    have high : y.val%8=1 ∨ y.val%8=5 := by omega
    rcases low with a|a <;> rcases high with b|b <;> rw [a,b] <;> decide
  have eq (a b : Target) (trit : record a=record b) (bit : a.val%8=b.val%8) :
      hit a=hit b := by
    apply Bool.eq_iff_iff.mpr
    rw [hit,hit,at_three a.property,at_three b.property]
    exact MovingCut.same_three a.property b.property trit bit
  exact choose.imp (eq _ _ h) (eq _ _ (h.trans (same x).symm))

theorem permits (x : Target) (b : Bool) :
    Permits record (fun _ => ()) (fun y => hit y=b) x ↔ hit x=b ∧ hit (twin x)=b := by
  constructor
  · exact fun all => ⟨all x rfl rfl,all (twin x) (same x) rfl⟩
  intro both y sameInput _
  exact (two_options sameInput).elim (fun h => h.trans both.1) (fun h => h.trans both.2)

theorem exact_open (x : Target) :
    MovingCutDemo.split x.val=true ↔ OpenAt record (fun _ => ()) (fun y => hit y=true) x := by
  have neg : (fun y => ¬hit y=true)=(fun y => hit y=false) := by funext y; simp
  rw [OpenAt,neg,permits,permits]
  change (hit x != hit (twin x))=true ↔ _
  cases hit x <;> cases hit (twin x) <;> decide

#print axioms MovingCutProof.at_zero
#print axioms MovingCutProof.at_one
#print axioms MovingCutProof.at_two
#print axioms MovingCutProof.at_three
#print axioms MovingCutProof.exact_open
end MovingCutProof
