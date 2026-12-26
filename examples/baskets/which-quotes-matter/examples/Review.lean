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


def quotes0 (i j : Nat) : Bool := ([[true, false], [false, true], [true, true], [true, false]][i]?.getD [])[j]?.getD false
def groups0 (i : Nat) : Nat := [0, 0, 0, 0][i]?.getD 0
def best0 (i : Nat) : Nat := [0, 1][i]?.getD 0
def chosen0 (i : Nat) : Nat := [0, 1][i]?.getD 0
def assign0 (i : Nat) : Nat := [0, 1, 0, 0][i]?.getD 0
def choice0 (i : Nat) : Nat := [0, 1, 0, 0][i]?.getD 0
theorem claim_0 (h : Nat) (hh : 0<h) : both (Smallest 2 h 4 quotes0 groups0 2 best0) (Smallest 2 h 4 quotes0 groups0 2 chosen0) := by
  have best : Smallest 2 h 4 quotes0 groups0 2 best0 := (KeepQuotes.price_law 2 h 4 quotes0 groups0 2 best0 hh).mpr ⟨fits rfl,covers assign0 rfl,tight rfl⟩
  refine ⟨best,?_⟩
  exact (KeepQuotes.price_law 2 h 4 quotes0 groups0 2 chosen0 hh).mpr ⟨fits rfl,covers choice0 rfl,tight rfl⟩

def quotes1 (i j : Nat) : Bool := ([[true, false], [false, true], [true, true], [true, false]][i]?.getD [])[j]?.getD false
def groups1 (i : Nat) : Nat := [0, 0, 0, 1][i]?.getD 0
def best1 (i : Nat) : Nat := [0, 1, 3][i]?.getD 0
def chosen1 (i : Nat) : Nat := [0, 1][i]?.getD 0
def assign1 (i : Nat) : Nat := [0, 1, 0, 2][i]?.getD 0
theorem claim_1 (h : Nat) (hh : 0<h) : both (Smallest 2 h 4 quotes1 groups1 3 best1) (both (Fits 2 4 chosen1) (both (InScope 2 h 4 quotes1 groups1 (Screen 2 quotes1 groups1 3)) (both (Has (addN 2 h) 4 3 (Screen 2 quotes1 groups1 3) (Probe 2 quotes1 3)) (deny (Has (addN 2 h) 2 3 (Pull chosen1 (Screen 2 quotes1 groups1 3)) (Probe 2 quotes1 3)))))) := by
  have best : Smallest 2 h 4 quotes1 groups1 3 best1 := (KeepQuotes.price_law 2 h 4 quotes1 groups1 3 best1 hh).mpr ⟨fits rfl,covers assign1 rfl,tight rfl⟩
  refine ⟨best,?_⟩
  refine ⟨fits rfl,screen_law _ _ _ _ _ _,?_⟩
  exact gap_law 2 h 4 quotes1 groups1 2 chosen1 3 hh (show 3<4 by decide) (lost rfl)

def quotes2 (i j : Nat) : Bool := ([[true, false], [false, true], [true, true], [true, false]][i]?.getD [])[j]?.getD false
def groups2 (i : Nat) : Nat := [0, 0, 0, 0][i]?.getD 0
def best2 (i : Nat) : Nat := [0, 1][i]?.getD 0
def chosen2 (i : Nat) : Nat := [1, 3][i]?.getD 0
def assign2 (i : Nat) : Nat := [0, 1, 0, 0][i]?.getD 0
def choice2 (i : Nat) : Nat := [1, 0, 0, 1][i]?.getD 0
theorem claim_2 (h : Nat) (hh : 0<h) : both (Smallest 2 h 4 quotes2 groups2 2 best2) (Smallest 2 h 4 quotes2 groups2 2 chosen2) := by
  have best : Smallest 2 h 4 quotes2 groups2 2 best2 := (KeepQuotes.price_law 2 h 4 quotes2 groups2 2 best2 hh).mpr ⟨fits rfl,covers assign2 rfl,tight rfl⟩
  refine ⟨best,?_⟩
  exact (KeepQuotes.price_law 2 h 4 quotes2 groups2 2 chosen2 hh).mpr ⟨fits rfl,covers choice2 rfl,tight rfl⟩

def quotes3 (i j : Nat) : Bool := ([[true, false], [false, true], [true, true], [true, false]][i]?.getD [])[j]?.getD false
def groups3 (i : Nat) : Nat := [0, 0, 0, 0][i]?.getD 0
def best3 (i : Nat) : Nat := [0, 1][i]?.getD 0
def chosen3 (i : Nat) : Nat := [2, 3, 1][i]?.getD 0
def assign3 (i : Nat) : Nat := [0, 1, 0, 0][i]?.getD 0
def choice3 (i : Nat) : Nat := [1, 2, 0, 1][i]?.getD 0
theorem claim_3 (h : Nat) (hh : 0<h) : both (Smallest 2 h 4 quotes3 groups3 2 best3) (both (Sound 2 h 4 quotes3 groups3 3 chosen3) (deny (Smallest 2 h 4 quotes3 groups3 3 chosen3))) := by
  have best : Smallest 2 h 4 quotes3 groups3 2 best3 := (KeepQuotes.price_law 2 h 4 quotes3 groups3 2 best3 hh).mpr ⟨fits rfl,covers assign3 rfl,tight rfl⟩
  refine ⟨best,?_⟩
  refine ⟨(KeepQuotes.exact_law _ _ _ _ _ _ _ hh).mpr ⟨fits rfl,covers choice3 rfl⟩,?_⟩
  intro b;exact (show ¬3≤2 by decide) (b.2 2 best3 best.1)

def quotes4 (i j : Nat) : Bool := ([[true, false], [false, true], [true, true], [true, false]][i]?.getD [])[j]?.getD false
def groups4 (i : Nat) : Nat := [0, 0, 0, 0][i]?.getD 0
def best4 (i : Nat) : Nat := [0, 1][i]?.getD 0
def chosen4 (i : Nat) : Nat := [1, 2][i]?.getD 0
def assign4 (i : Nat) : Nat := [0, 1, 0, 0][i]?.getD 0
theorem claim_4 (h : Nat) (hh : 0<h) : both (Smallest 2 h 4 quotes4 groups4 2 best4) (both (Fits 2 4 chosen4) (both (InScope 2 h 4 quotes4 groups4 (Screen 2 quotes4 groups4 0)) (both (Has (addN 2 h) 4 3 (Screen 2 quotes4 groups4 0) (Probe 2 quotes4 0)) (deny (Has (addN 2 h) 2 3 (Pull chosen4 (Screen 2 quotes4 groups4 0)) (Probe 2 quotes4 0)))))) := by
  have best : Smallest 2 h 4 quotes4 groups4 2 best4 := (KeepQuotes.price_law 2 h 4 quotes4 groups4 2 best4 hh).mpr ⟨fits rfl,covers assign4 rfl,tight rfl⟩
  refine ⟨best,?_⟩
  refine ⟨fits rfl,screen_law _ _ _ _ _ _,?_⟩
  exact gap_law 2 h 4 quotes4 groups4 2 chosen4 0 hh (show 0<4 by decide) (lost rfl)

def quotes5 (i j : Nat) : Bool := ([[true, false], [false, true], [true, true], [true, false]][i]?.getD [])[j]?.getD false
def groups5 (i : Nat) : Nat := [0, 0, 0, 0][i]?.getD 0
def best5 (i : Nat) : Nat := [0, 1][i]?.getD 0
def chosen5 (i : Nat) : Nat := [][i]?.getD 0
def assign5 (i : Nat) : Nat := [0, 1, 0, 0][i]?.getD 0
theorem claim_5 (h : Nat) (hh : 0<h) : both (Smallest 2 h 4 quotes5 groups5 2 best5) (both (Fits 0 4 chosen5) (both (InScope 2 h 4 quotes5 groups5 (Screen 2 quotes5 groups5 0)) (both (Has (addN 2 h) 4 3 (Screen 2 quotes5 groups5 0) (Probe 2 quotes5 0)) (deny (Has (addN 2 h) 0 3 (Pull chosen5 (Screen 2 quotes5 groups5 0)) (Probe 2 quotes5 0)))))) := by
  have best : Smallest 2 h 4 quotes5 groups5 2 best5 := (KeepQuotes.price_law 2 h 4 quotes5 groups5 2 best5 hh).mpr ⟨fits rfl,covers assign5 rfl,tight rfl⟩
  refine ⟨best,?_⟩
  refine ⟨fits rfl,screen_law _ _ _ _ _ _,?_⟩
  exact gap_law 2 h 4 quotes5 groups5 0 chosen5 0 hh (show 0<4 by decide) (lost rfl)

def quotes6 (i j : Nat) : Bool := ([][i]?.getD [])[j]?.getD false
def groups6 (i : Nat) : Nat := [][i]?.getD 0
def best6 (i : Nat) : Nat := [][i]?.getD 0
def chosen6 (i : Nat) : Nat := [][i]?.getD 0
def assign6 (i : Nat) : Nat := [][i]?.getD 0
def choice6 (i : Nat) : Nat := [][i]?.getD 0
theorem claim_6 (h : Nat) (hh : 0<h) : both (Smallest 0 h 0 quotes6 groups6 0 best6) (Smallest 0 h 0 quotes6 groups6 0 chosen6) := by
  have best : Smallest 0 h 0 quotes6 groups6 0 best6 := (KeepQuotes.price_law 0 h 0 quotes6 groups6 0 best6 hh).mpr ⟨fits rfl,covers assign6 rfl,tight rfl⟩
  refine ⟨best,?_⟩
  exact (KeepQuotes.price_law 0 h 0 quotes6 groups6 0 chosen6 hh).mpr ⟨fits rfl,covers choice6 rfl,tight rfl⟩

def quotes7 (i j : Nat) : Bool := ([[], []][i]?.getD [])[j]?.getD false
def groups7 (i : Nat) : Nat := [0, 0][i]?.getD 0
def best7 (i : Nat) : Nat := [0][i]?.getD 0
def chosen7 (i : Nat) : Nat := [0][i]?.getD 0
def assign7 (i : Nat) : Nat := [0, 0][i]?.getD 0
def choice7 (i : Nat) : Nat := [0, 0][i]?.getD 0
theorem claim_7 (h : Nat) (hh : 0<h) : both (Smallest 0 h 2 quotes7 groups7 1 best7) (Smallest 0 h 2 quotes7 groups7 1 chosen7) := by
  have best : Smallest 0 h 2 quotes7 groups7 1 best7 := (KeepQuotes.price_law 0 h 2 quotes7 groups7 1 best7 hh).mpr ⟨fits rfl,covers assign7 rfl,tight rfl⟩
  refine ⟨best,?_⟩
  exact (KeepQuotes.price_law 0 h 2 quotes7 groups7 1 chosen7 hh).mpr ⟨fits rfl,covers choice7 rfl,tight rfl⟩

def quotes8 (i j : Nat) : Bool := ([[], []][i]?.getD [])[j]?.getD false
def groups8 (i : Nat) : Nat := [0, 1][i]?.getD 0
def best8 (i : Nat) : Nat := [0, 1][i]?.getD 0
def chosen8 (i : Nat) : Nat := [0][i]?.getD 0
def assign8 (i : Nat) : Nat := [0, 1][i]?.getD 0
theorem claim_8 (h : Nat) (hh : 0<h) : both (Smallest 0 h 2 quotes8 groups8 2 best8) (both (Fits 1 2 chosen8) (both (InScope 0 h 2 quotes8 groups8 (Screen 0 quotes8 groups8 1)) (both (Has (addN 0 h) 2 1 (Screen 0 quotes8 groups8 1) (Probe 0 quotes8 1)) (deny (Has (addN 0 h) 1 1 (Pull chosen8 (Screen 0 quotes8 groups8 1)) (Probe 0 quotes8 1)))))) := by
  have best : Smallest 0 h 2 quotes8 groups8 2 best8 := (KeepQuotes.price_law 0 h 2 quotes8 groups8 2 best8 hh).mpr ⟨fits rfl,covers assign8 rfl,tight rfl⟩
  refine ⟨best,?_⟩
  refine ⟨fits rfl,screen_law _ _ _ _ _ _,?_⟩
  exact gap_law 0 h 2 quotes8 groups8 1 chosen8 1 hh (show 1<2 by decide) (lost rfl)

def quotes9 (i j : Nat) : Bool := ([[true, false, false], [false, true, false], [true, true, true], [false, false, true], [false, true, true], [true, false, false]][i]?.getD [])[j]?.getD false
def groups9 (i : Nat) : Nat := [0, 0, 0, 0, 1, 2][i]?.getD 0
def best9 (i : Nat) : Nat := [0, 1, 3, 4, 5][i]?.getD 0
def chosen9 (i : Nat) : Nat := [0, 1, 3, 4, 5][i]?.getD 0
def assign9 (i : Nat) : Nat := [0, 1, 0, 2, 3, 4][i]?.getD 0
def choice9 (i : Nat) : Nat := [0, 1, 0, 2, 3, 4][i]?.getD 0
theorem claim_9 (h : Nat) (hh : 0<h) : both (Smallest 3 h 6 quotes9 groups9 5 best9) (Smallest 3 h 6 quotes9 groups9 5 chosen9) := by
  have best : Smallest 3 h 6 quotes9 groups9 5 best9 := (KeepQuotes.price_law 3 h 6 quotes9 groups9 5 best9 hh).mpr ⟨fits rfl,covers assign9 rfl,tight rfl⟩
  refine ⟨best,?_⟩
  exact (KeepQuotes.price_law 3 h 6 quotes9 groups9 5 chosen9 hh).mpr ⟨fits rfl,covers choice9 rfl,tight rfl⟩

def quotes10 (i j : Nat) : Bool := ([[true, false], [false, true], [true, true], [true, false]][i]?.getD [])[j]?.getD false
def groups10 (i : Nat) : Nat := [0, 1, 2, 3][i]?.getD 0
def best10 (i : Nat) : Nat := [0, 1, 2, 3][i]?.getD 0
def chosen10 (i : Nat) : Nat := [0, 1, 2, 3][i]?.getD 0
def assign10 (i : Nat) : Nat := [0, 1, 2, 3][i]?.getD 0
def choice10 (i : Nat) : Nat := [0, 1, 2, 3][i]?.getD 0
theorem claim_10 (h : Nat) (hh : 0<h) : both (Smallest 2 h 4 quotes10 groups10 4 best10) (Smallest 2 h 4 quotes10 groups10 4 chosen10) := by
  have best : Smallest 2 h 4 quotes10 groups10 4 best10 := (KeepQuotes.price_law 2 h 4 quotes10 groups10 4 best10 hh).mpr ⟨fits rfl,covers assign10 rfl,tight rfl⟩
  refine ⟨best,?_⟩
  exact (KeepQuotes.price_law 2 h 4 quotes10 groups10 4 chosen10 hh).mpr ⟨fits rfl,covers choice10 rfl,tight rfl⟩

def quotes11 (i j : Nat) : Bool := ([[true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true]][i]?.getD [])[j]?.getD false
def groups11 (i : Nat) : Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0
def best11 (i : Nat) : Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16][i]?.getD 0
def chosen11 (i : Nat) : Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16][i]?.getD 0
def assign11 (i : Nat) : Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16][i]?.getD 0
def choice11 (i : Nat) : Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16][i]?.getD 0
theorem claim_11 (h : Nat) (hh : 0<h) : both (Smallest 17 h 17 quotes11 groups11 17 best11) (Smallest 17 h 17 quotes11 groups11 17 chosen11) := by
  have best : Smallest 17 h 17 quotes11 groups11 17 best11 := (KeepQuotes.price_law 17 h 17 quotes11 groups11 17 best11 hh).mpr ⟨fits rfl,covers assign11 rfl,tight rfl⟩
  refine ⟨best,?_⟩
  exact (KeepQuotes.price_law 17 h 17 quotes11 groups11 17 chosen11 hh).mpr ⟨fits rfl,covers choice11 rfl,tight rfl⟩
