import Batches

/-! Many possible sources may give the same target. A batch must
separate only source pairs that would change that requested target. -/
namespace MissingReply
open CleanPeaches.CorpusReceipt

variable {Q W Z : Type}

def errors (truth : Q → Bool) : List Q → Replies → ℕ
  | x::xs, some b::ys => (if truth x = b then 0 else 1) + errors truth xs ys
  | _::xs, none::ys => errors truth xs ys
  | _, _ => 0

def compatible (truth : Q → Bool) (xs : List Q) (e f : ℕ) (ys : Replies) :=
  xs.length = ys.length ∧ ys.count none ≤ e ∧ errors truth xs ys ≤ f

theorem counted (ask : Test Q) (xs : List Q) (s : Stock) (e : ℕ) (ys : Replies) (i : Model) :
    allowed ask xs s e ys i ↔
      xs.length = ys.length ∧ ys.count none ≤ e ∧ errors (fun q => ask q i) xs ys < s i := by
  induction xs generalizing s e ys with
  | nil => cases ys <;> simp [allowed,errors]
  | cons x xs ih =>
    cases ys with
    | nil => simp [allowed]
    | cons b ys =>
      cases b with
      | none =>
        cases e with
        | zero => simp [allowed]
        | succ e => simp [allowed,errors,ih]
      | some b =>
        simp [allowed,errors,revise,ih]
        split_ifs <;> omega

def duo (a b : Q → Bool) : Test Q := fun x i => if i = 1 then b x else a x
def two (f : ℕ) : Stock := fun i => if i = 2 then 0 else f+1

theorem pair_test (a b : Q → Bool) (xs : List Q) (e f : ℕ) :
    (∀ r, compatible a xs e f r → compatible b xs e f r → False) ↔
    gap e f ≤ (xs.filter fun x => a x != b x).length := by
  have ha (r : Replies) : allowed (duo a b) xs (two f) e r 0 ↔ compatible a xs e f r := by
    rw [counted]
    simp [two,duo,compatible]
  have hb (r : Replies) : allowed (duo a b) xs (two f) e r 1 ↔ compatible b xs e f r := by
    rw [counted]
    simp [two,duo,compatible]
  have hc (r : Replies) : ¬allowed (duo a b) xs (two f) e r 2 := by
    rw [counted]
    simp [two]
  have calcPair : dist (duo a b) xs 0 1 = (xs.filter fun x => a x != b x).length := by
    simp [dist,duo]
  constructor
  · intro sep
    have safe : exactOn (duo a b) xs (two f) e := by
      intro r i j h1 h2
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact (hc r h1).elim
        | exact (hc r h2).elim
        | exact (sep r ((ha r).mp h1) ((hb r).mp h2)).elim
        | exact (sep r ((ha r).mp h2) ((hb r).mp h1)).elim
    have h := (fixed_iff ..).mp safe 0 1 (by decide) (Nat.succ_pos f) (Nat.succ_pos f)
    rw [calcPair] at h
    norm_num [two] at h
    unfold gap
    omega
  intro wide r left right
  have fit : fits (duo a b) xs (two f) e := by
    intro i j ne x y
    have rev := (dist_comm (duo a b) xs 1 0).trans calcPair
    unfold gap at wide
    fin_cases i <;> fin_cases j <;> first
      | exact (ne rfl).elim
      | simp [two,calcPair,rev] at x y ⊢
    all_goals omega
  exact (by decide : (0:Model) ≠ 1)
    ((fixed_iff ..).mpr fit r 0 1 ((ha r).mpr left) ((hb r).mpr right))

abbrev Record (truth : W → Q → Bool) (xs : List Q) (e f : ℕ) :=
  {w : W × Replies // compatible (truth w.1) xs e f w.2}

theorem target_iff (truth : W → Q → Bool) (target : W → Z)
    (xs : List Q) (e f : ℕ) :
    Decodes (fun w : Record truth xs e f => w.val.2)
      (fun w => target w.val.1) (fun _ => ()) ↔
    ∀ a b, target a ≠ target b →
      gap e f ≤ (xs.filter fun x => truth a x != truth b x).length := by
  rw [decodes_iff]
  constructor
  · intro yes a b ne
    apply (pair_test ..).mp
    intro r left right
    exact ne (yes ⟨(a,r),left⟩ ⟨(b,r),right⟩ rfl rfl)
  · rintro sep ⟨⟨a,r⟩,left⟩ ⟨⟨b,t⟩,right⟩ eq _
    change r = t at eq
    subst t
    by_contra ne
    exact (pair_test ..).mpr (sep a b ne) r left right

#print axioms target_iff
end MissingReply
