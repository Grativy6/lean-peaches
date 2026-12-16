import Account
import Batches

/-! A fixed list must still work after any choice of one missing
address in each candidate story. Use Room B's exact mismatch criterion
on those three damaged response laws. -/
namespace OneLoss
open MissingReply

variable {Q : Type} [DecidableEq Q]
variable {ask : Test Q} {tag : Address → Q} {xs : List Q} {e f : ℕ}

def damaged (ask : Test Q) (lost : Model → Option Q) : Test Q :=
  fun x i => stored ask x i (lost i)

def fixed (ask : Test Q) (xs : List Q) (e f : ℕ) :=
  ∀ lost : Model → Option Q, exactOn (damaged ask lost) xs (MissingReply.start f) e

/-- Every other address has the same answer under all three clean designs. -/
def onlySix (ask : Test Q) (tag : Address → Q) :=
  ∀ x i j, ask x i ≠ ask x j →
    (∃ b, x = tag (i,b)) ∨ (∃ b, x = tag (j,b))

def hits (tag : Address → Q) (xs : List Q) (i : Model) (b : Bool) :=
  xs.count (tag (i,b))

def weak (tag : Address → Q) (xs : List Q) (i : Model) :=
  min (hits tag xs i false) (hits tag xs i true)

theorem weak_le (tag : Address → Q) (xs : List Q) (i : Model) (b : Bool) :
    weak tag xs i ≤ hits tag xs i b := by
  unfold weak
  cases b
  · exact min_le_left _ _
  exact min_le_right _ _

/-- At most one of a pair is lost in the opposite history. -/
theorem survives (pair : Pairs ask tag) (lost : Model → Option Q)
    (i j : Model) (ne : i ≠ j) : ∃ b : Bool,
      damaged ask lost (tag (i,b)) i ≠ damaged ask lost (tag (i,b)) j := by
  obtain ⟨b,out⟩ : ∃ b : Bool, lost j ≠ some (tag (i,b)) := by
    by_cases h : lost j = some (tag (i,false))
    · refine ⟨true,?_⟩
      rw [h]
      simp [pair.inj.eq_iff]
    exact ⟨false,h⟩
  refine ⟨b,?_⟩
  simp only [damaged,stored,ite_eq_right out,pair.means]
  split <;> simp [ne]

theorem count_hits (ask : Test Q) (xs : List Q) (i j : Model) (u v : Q)
    (ne : u ≠ v) (one : ask u i ≠ ask u j) (two : ask v i ≠ ask v j) :
    xs.count u + xs.count v ≤ dist ask xs i j := by
  induction xs with
  | nil => simp [MissingReply.dist]
  | cons a xs ih =>
    rw [dist_head,List.count_cons,List.count_cons]
    by_cases p : a=u
    · subst a; simp [ne,one];omega
    by_cases q : a=v
    · subst a; simp [p,two];omega
    simp [p,q]
    split <;> omega

theorem fixed_upper (pair : Pairs ask tag)
    (bill : ∀ i j, i ≠ j → gap e f ≤ weak tag xs i + weak tag xs j) :
    fixed ask xs e f := by
  intro lost
  rw [fixed_iff]
  intro i j ne _ _
  obtain ⟨a,hi⟩ := survives pair lost i j ne
  obtain ⟨b,hj⟩ := survives pair lost j i ne.symm
  have diff : tag (i,a) ≠ tag (j,b) := fun eq => ne (congrArg Prod.fst (pair.inj eq))
  have pay := (bill i j ne).trans ((Nat.add_le_add (weak_le tag xs i a)
    (weak_le tag xs j b)).trans (count_hits _ xs i j _ _ diff hi hj.symm))
  simp only [MissingReply.start,gap] at *
  omega

theorem hide (pair : Pairs ask tag) (only : onlySix ask tag)
    (i j : Model) (ne : i ≠ j) (a b : Bool) :
    ∃ lost : Model → Option Q, ∀ xs, dist (damaged ask lost) xs i j ≤
      hits tag xs i a + hits tag xs j b := by
  let lost : Model → Option Q := fun k =>
    if k = i then some (tag (j,!b)) else some (tag (i,!a))
  have change (x : Q) (h : damaged ask lost x i ≠ damaged ask lost x j) :
      x = tag (i,a) ∨ x = tag (j,b) := by
    have left : lost i = some (tag (j,!b)) := by simp [lost]
    have right : lost j = some (tag (i,!a)) := by simp [lost,ne.symm]
    by_cases p : x = tag (i,!a)
    · subst x
      simp [damaged,stored,pair.means,left,right] at h
    by_cases q : x = tag (j,!b)
    · subst x
      simp [damaged,stored,pair.means,left,right] at h
    have clean : ask x i ≠ ask x j := by
      simpa [damaged,stored,left,right,Ne.symm p,Ne.symm q] using h
    rcases only x i j clean with ⟨c,rfl⟩|⟨c,rfl⟩
    · left
      cases a <;> cases c <;> simp_all
    right
    cases b <;> cases c <;> simp_all
  refine ⟨lost,fun xs => ?_⟩
  unfold hits
  induction xs with
  | nil => simp [MissingReply.dist]
  | cons x xs ih =>
    rw [dist_head,List.count_cons,List.count_cons]
    split
    · split_ifs <;> omega
    rename_i no
    rcases change x no with rfl|rfl <;> simp <;> split_ifs <;> omega

theorem fixed_iff_pairs (pair : Pairs ask tag) (only : onlySix ask tag) :
    fixed ask xs e f ↔ ∀ i j, i ≠ j → gap e f ≤ weak tag xs i + weak tag xs j := by
  refine ⟨?_,fixed_upper pair⟩
  intro ok i j ne
  have chooseSide (i : Model) : ∃ b, weak tag xs i = hits tag xs i b := by
    unfold weak
    rcases min_choice (hits tag xs i false) (hits tag xs i true) with choice|choice
    · exact ⟨false,choice⟩
    exact ⟨true,choice⟩
  obtain ⟨a,ha⟩ := chooseSide i
  obtain ⟨b,hb⟩ := chooseSide j
  obtain ⟨loss,expose⟩ := hide pair only i j ne a b
  have need := (fixed_iff _ _ _ _).mp (ok loss) i j ne (Nat.succ_pos f) (Nat.succ_pos f)
  have left := expose xs
  rw [ha,hb]
  unfold gap
  simp only [MissingReply.start] at need
  omega

def sideCost (tag : Address → Q) (xs : List Q) (b : Bool) :=
  hits tag xs 0 b + hits tag xs 1 b + hits tag xs 2 b

theorem two_sides (pair : Pairs ask tag) (xs : List Q) :
    sideCost tag xs false + sideCost tag xs true ≤ xs.length := by
  induction xs with
  | nil => simp [sideCost,hits]
  | cons x xs ih =>
    by_cases found : ∃ t, x = tag t
    · obtain ⟨⟨i,b⟩,rfl⟩ := found
      unfold sideCost hits at *
      fin_cases i <;> cases b <;> simp [pair.inj.eq_iff] <;> omega
    push Not at found
    simp [sideCost,hits,found] at ih ⊢
    omega

theorem fixed_lower (pair : Pairs ask tag) (only : onlySix ask tag)
    (ok : fixed ask xs e f) : 2 * fixedCost e f ≤ xs.length := by
  have bill := (fixed_iff_pairs pair only).mp ok
  have one := bill 0 1 (by decide)
  have two := bill 0 2 (by decide)
  have three := bill 1 2 (by decide)
  have all (b : Bool) : fixedCost e f ≤ sideCost tag xs b := by
    have a := weak_le tag xs 0 b
    have c := weak_le tag xs 1 b
    have d := weak_le tag xs 2 b
    unfold fixedCost sideCost
    omega
  have lim := two_sides pair xs
  have left := all false
  have right := all true
  omega

def mailing (tag : Address → Q) (e f : ℕ) : List Q :=
  let half := fun b => balanced (tag (0,b)) (tag (1,b)) (tag (2,b)) (gap e f)
  half false ++ half true

omit [DecidableEq Q] in
theorem mail_size (tag : Address → Q) (e f : ℕ) :
    (mailing tag e f).length = 2 * fixedCost e f := by
  simp only [mailing,List.length_append,length_balanced]
  omega

theorem always (pair : Pairs ask tag) (e f : ℕ) : fixed ask (mailing tag e f) e f := by
  apply fixed_upper pair
  have freq (i : Model) (b : Bool) :
      hits tag (mailing tag e f) i b =
        if i=0 then gap e f/2 else (gap e f+1)/2 := by
    fin_cases i <;> cases b <;>
      simp [hits,mailing,balanced,List.count_replicate,pair.inj.eq_iff]
  intro i j ne
  simp only [weak,freq,min_self]
  by_cases a : i=0
  · rw [ite_eq_left a,ite_eq_right (show j ≠ 0 from fun eq => ne (a.trans eq.symm))]
    omega
  rw [ite_eq_right a]
  split <;> omega

theorem fixed_price (pair : Pairs ask tag) (only : onlySix ask tag) (e f h : ℕ) :
    (∃ xs, fixed ask xs e f ∧ xs.length ≤ h) ↔ 2 * fixedCost e f ≤ h := by
  constructor
  · rintro ⟨xs,ok,le⟩
    exact (fixed_lower pair only ok).trans le
  exact fun lim => ⟨_,always pair e f,(mail_size tag e f).trans_le lim⟩

#print axioms fixed_iff_pairs
#print axioms fixed_price
end OneLoss
