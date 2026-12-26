import KeepQuotes

/- Every acceptance below needs proof terms from a bounded Boolean test.
   The conclusion concerns all queries and any positive hidden width. -/
open RunNames LineItems Redactions KeepQuotes
namespace CheckCopy

def sweep : Nat → (Nat → Bool) → Bool
  | 0,_ => true
  | n+1,f => sweep n f && f n

def good (t : Nat) (d : Menu) (g : View) (i j : Nat) :=
  sameN (g i) (g j) && sweep t (fun x => d i x || !d j x)

def bounds (r m : Nat) (f : View) := sweep r (fun b => decide (f b<m))
def backed (t m : Nat) (d : Menu) (g : View) (r : Nat) (f useSlot : View) :=
  sweep m (fun i => decide (useSlot i<r) && good t d g i (f (useSlot i)))
def sparse (t : Nat) (d : Menu) (g : View) (r : Nat) (f : View) :=
  sweep r (fun i => sweep r (fun j => sameN i j || !good t d g (f i) (f j)))
def absent (t : Nat) (d : Menu) (g : View) (r : Nat) (f : View) (i : Nat) :=
  sweep r (fun j => !good t d g i (f j))

theorem scanned (n : Nat) (f : Nat → Bool) :
    sweep n f=true ↔ ∀ i,i<n → f i=true := by
  induction n with
  | zero => exact ⟨fun _ _ e => (Nat.not_lt_zero _ e).elim,fun _ => rfl⟩
  | succ n ih =>
    rw [sweep,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨u,v⟩ i hi
      by_cases e : i=n
      · subst i;exact v
      · exact u _ (by omega)
    · exact fun u => ⟨fun i hi => u _ (Nat.lt_succ_of_lt hi),u _ (Nat.lt_succ_self _)⟩

theorem good_iff (t : Nat) (d : Menu) (g : View) (i j : Nat) :
    good t d g i j=true ↔ Serves t d g i j := by
  rw [good,Bool.and_eq_true,scanned]
  constructor
  · rintro ⟨h,all⟩
    refine ⟨show g i=g j from of_decide_eq_true h,?_⟩
    intro x hx u
    have a := all x hx
    change d i x=false at u
    change d j x=false
    simpa [u] using a
  · rintro ⟨h,a⟩
    refine ⟨decide_eq_true (show g i=g j from h),?_⟩
    intro x hx
    cases e : d i x with
    | true => rfl
    | false =>
      have q : d j x=false := a x hx e
      rw [q];rfl

theorem fits {r m : Nat} {f : View} (e : bounds r m f=true) : Fits r m f :=
  fun b hb => show f b<m from of_decide_eq_true ((scanned _ _).mp e b hb)

theorem covers {t m r : Nat} {d : Menu} {g f : View} (p : View)
    (yes : backed t m d g r f p=true) : Covers t m d g r f := by
  intro i hi
  have v := (scanned _ _).mp yes i hi
  rw [Bool.and_eq_true] at v
  exact ⟨p i,show p i<r from of_decide_eq_true v.1,(good_iff _ _ _ _ _).mp v.2⟩

theorem tight {t r : Nat} {d : Menu} {g f : View} (yes : sparse t d g r f=true) :
    Tight t d g r f := by
  intro i j hi hj z
  have v := (scanned _ _).mp ((scanned _ _).mp yes i hi) j hj
  rw [(good_iff _ _ _ _ _).mpr z] at v
  have eq : sameN i j=true := by simpa using v
  exact (show i=j from of_decide_eq_true eq)

theorem lost {t r : Nat} {d : Menu} {g f : View} {i : Nat}
    (no : absent t d g r f i=true) :
    ∀ j,j<r → ¬Serves t d g i (f j) := by
  intro j hj z
  have p := (scanned _ _).mp no j hj
  rw [(good_iff _ _ _ _ _).mpr z] at p
  contradiction

end CheckCopy
open CheckCopy


def quotes0 (i j : Nat) : Bool := ([[false, false, true, true], [false, true, false, true], [false, true, true, false], [true, false, false, true]][i]?.getD [])[j]?.getD false
def groups0 (i : Nat) : Nat := [0, 0, 0, 0][i]?.getD 0
def best0 (i : Nat) : Nat := [0, 1, 2, 3][i]?.getD 0
def chosen0 (i : Nat) : Nat := [0, 1, 2][i]?.getD 0
def assign0 (i : Nat) : Nat := [0, 1, 2, 3][i]?.getD 0
theorem claim_0 (h : Nat) (hh : 0<h) : both (Smallest 4 h 4 quotes0 groups0 4 best0) (both (Fits 3 4 chosen0) (both (InScope 4 h 4 quotes0 groups0 (Screen 4 quotes0 groups0 3)) (both (Has (addN 4 h) 4 5 (Screen 4 quotes0 groups0 3) (Probe 4 quotes0 3)) (deny (Has (addN 4 h) 3 5 (Pull chosen0 (Screen 4 quotes0 groups0 3)) (Probe 4 quotes0 3)))))) := by
  have best : Smallest 4 h 4 quotes0 groups0 4 best0 := (KeepQuotes.price_law 4 h 4 quotes0 groups0 4 best0 hh).mpr ⟨fits rfl,covers assign0 rfl,tight rfl⟩
  refine ⟨best,?_⟩
  refine ⟨fits rfl,screen_law _ _ _ _ _ _,?_⟩
  exact gap_law 4 h 4 quotes0 groups0 3 chosen0 3 hh (show 3<4 by decide) (lost rfl)
