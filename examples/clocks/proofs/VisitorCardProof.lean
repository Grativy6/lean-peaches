import VisitorCard
import CollatzMarks.Spare.Trit
import CleanPeaches.Translation.Permits

/-! Check the three possible answers on a partial record and
the distinction between locating the first and second visitors. -/
namespace VisitorCardProof
open CollatzMarks Halving Spare
open CleanPeaches.CorpusReceipt CleanPeaches.Layer
variable {n r s d m : ℕ}

theorem agree (z d cost gain h : ℕ) :
    VisitorCard.search z d cost gain h=Entrance.Pruned.search z d cost gain h := by
  induction h generalizing z d cost gain with
  | zero => rfl
  | succ h ih => simp only [VisitorCard.search,Entrance.Pruned.search,ih]

theorem early (n d : ℕ) :
    VisitorCard.early d (n%3^d)=Entrance.flags d 16 n := by
  unfold VisitorCard.early
  dsimp only
  rw [agree,agree,Entrance.Pruned.agree,Entrance.Pruned.agree]
  rfl

theorem special (lo : 9≤d) :
    VisitorCard.special r s (n%3^d)=true ↔ Gain n r s := by
  rw [VisitorCard.special,decide_eq_true_eq,labels,
    Nat.mod_mod_of_dvd n (show 19683∣3^d from pow_dvd_pow 3 lo)]

abbrev Card (r s : ℕ) := {x : ℕ // Stage x r s}
def tag (d : ℕ) (x : Card r s) := x.val%3^d
def slip (m : ℕ) (x : Card r s) := x.val%m
def question (d : ℕ) (x : Card r s) := Extra x.val r s d
def bit (x : Card r s) := decide (Second.peak x.val r s%4=0)
def partialRead (d : ℕ) (x : Card r s) := VisitorCard.partialAnswer r s d (tag d x)

theorem seen (x : Card r s) (cap : d≤10) :
    (partialRead d x).getD (bit x)=true ↔ question d x := by
  have flag : (9≤d ∧ VisitorCard.special r s (x.val%3^d)=true) ↔ (9≤d ∧ Gain x.val r s) :=
    and_congr_right fun lo => special lo
  rw [partialRead,VisitorCard.partialAnswer,tag,early,
    question,decision x.property cap,Double,bit]
  split_ifs <;> simp only [Bool.or_eq_true,beq_iff_eq,flag,Option.getD,decide_eq_true_eq,Bool.false_eq_true] at * <;> tauto

theorem with_bit (cap : d≤10) (r s : ℕ) :
    Decodes (tag (r:=r) (s:=s) d) (question d) bit := by
  apply (decodes_iff ..).mpr
  intro x y same eq
  apply propext
  rw [←seen x cap,←seen y cap,partialRead,partialRead,same,eq]

theorem exact_scope (x : Card r s) (cap : d≤10) (m : ℕ) :
    OpenAt (tag d) (slip m) (question d) x ↔
      partialRead d x=none ∧ ¬2^(r+(s+3))∣m := by
  constructor
  · intro gap
    have vary : ∃ y : Card r s, tag d y=tag d x ∧ slip m y=slip m x ∧
        (question d y ↔ ¬question d x) := by
      by_cases yes : question d x
      · have no := gap.1
        unfold Permits at no
        push Not at no
        obtain ⟨y,a,b,f⟩ := no
        exact ⟨y,a,b,by simp [f,yes]⟩
      have no := gap.2
      unfold Permits at no
      push Not at no
      obtain ⟨y,a,b,f⟩ := no
      exact ⟨y,a,b,by simp [f,yes]⟩
    obtain ⟨y,eq,sl,flip⟩ := vary
    have same : partialRead d y=partialRead d x := by rw [partialRead,partialRead,eq]
    rw [←seen y cap,←seen x cap,same] at flip
    constructor
    · cases h : partialRead d x with
      | none => rfl
      | some b => rw [h] at flip; exact (iff_not_self flip).elim
    intro full
    have bits : bit y=bit x := decide_eq_decide.mpr
      (y.property.stable x.property ((show y.val ≡ x.val [MOD m] from sl).of_dvd full))
    rw [bits] at flip
    exact iff_not_self flip
  rintro ⟨openCase,loss⟩
  obtain ⟨z,_,q,rem,same,flip⟩ := twin x.property loss d x.val
  let y : Card r s := ⟨z,q⟩
  have eq : tag d y=tag d x := same
  have disagree : question d y ↔ ¬question d x := by
    have he : partialRead d y=partialRead d x := by rw [partialRead,partialRead,eq]
    rw [←seen y cap,←seen x cap,he,openCase]
    simp only [Option.getD,bit,decide_eq_true_eq]
    exact flip
  exact ⟨fun yes => disagree.mp (yes y eq rem) (yes x rfl rfl),
    fun no => no y eq rem (disagree.mpr (no x rfl rfl))⟩

abbrev Positive (r s : ℕ) := {x : ℕ // Stage x r s ∧ Double x r s ∧ Gain x r s}
def digits (d : ℕ) (x : Positive r s) := x.val%3^d
def low (k : ℕ) (x : Positive r s) := x.val%2^k
def additional (x : Positive r s) := More x.val r s

theorem reads_second (high : 4≤r) (long : 7≤r+s) (x : Positive r s) :
    VisitorCard.second (digits 10 x)=true ↔ additional x := by
  obtain ⟨q,both,g⟩ := x.property
  rw [VisitorCard.second,decide_eq_true_eq,additional,more q high long g both]
  rfl

theorem ten (high : 4≤r) (long : 7≤r+s) (k : ℕ) :
    Decodes (digits (r:=r) (s:=s) 10) additional (low k) := by
  apply (decodes_iff ..).mpr
  intro x y same _
  exact propext (by rw [←reads_second high long,←reads_second high long,same])

theorem nine (high : 4≤r) (long : 7≤r+s) (x : Positive r s) (k : ℕ) :
    OpenAt (digits 9) (low k) additional x := by
  obtain ⟨q,both,g⟩ := x.property
  obtain ⟨n,_,other,b,gain,tagEq,same,_,flip⟩ :=
    trit q high long g both (by decide : 0<1) k x.val
  let y : Positive r s := ⟨n,other,b,gain⟩
  change additional y ↔ ¬additional x at flip
  exact ⟨fun yes => flip.mp (yes y tagEq same) (yes x rfl rfl),
    fun no => no y tagEq same (flip.mpr (no x rfl rfl))⟩

end VisitorCardProof
