import ThirdCall

/-! A fixed question about visit two. Count the retained original rows
needed at three horizons. The next schedule reuses the first, then the
second, with the same signs +-- throughout. -/
namespace PrimeWorkshop.Staircase
open CleanPeaches.FirstDifferent CleanPeaches.Continuation
open Change TwoVisits Carry

abbrev R := Row ℕ ℕ
abbrev Stages := List (List (Tail ℕ))

def prefixes : List R :=
  (paths (plusMinusMinus,green,none)).map fun p => ⟨p.2,change p,p.2⟩

def row2 : R := ⟨2,0,2⟩
def row32 : R := ⟨32,3,32⟩
def row46 : R := ⟨46,17,46⟩
def row18 : R := ⟨18,11,18⟩
def two := [row2,row32]
def three := [row2,row32,row46]
def four := [row46,row32,row18,row2]

def options (later : Bool) (q : Option Bool) : List (Tail ℕ) :=
  (pool.filter fun i => (Triangle.answer i,packet later i) == (plusMinusMinus,q)).map
    fun i => ⟨i,i,0⟩

def nextSeven : Stages := [options false seven]
def quiets : Stages := [options false none,options true none]

def Works (xs : List R) (s : Stages) :=
  Equivalent Row.paid Row.label (continueWith line prefixes s) (continueWith line xs s)

def ThroughThree (xs : List R) :=
  Works xs [] ∧ ∀ q, Works xs [options false q]

def ThroughFour (xs : List R) :=
  ThroughThree xs ∧ ∀ q r, Works xs [options false q, options true r]

def prices (xs : List R) :=
  (keep Row.paid Row.label xs).map fun x => (x.paid,x.label)

theorem prices_ok {xs ys : List R} (eq : prices xs = prices ys) :
    Equivalent Row.paid Row.label xs ys := by
  have read (rs : List R) (b : ℕ) (e : Option ℕ) :
      has Row.paid Row.label rs b e ↔ has Prod.fst Prod.snd (prices rs) b e := by
    rw [←preserves Row.paid Row.label rs b e]
    simp [prices,has]
  intro b e
  rw [read xs,read ys,eq]

set_option maxHeartbeats 8000000 in
theorem retained_lists : prefixes.length = 16 ∧
    keep Row.paid Row.label prefixes = two ∧ trim line prefixes = four ∧
    (∀ x ∈ two, x ∈ prefixes) ∧ (∀ x ∈ three, x ∈ prefixes) := by decide +kernel

theorem two_now : Works two [] := by
  change Equivalent Row.paid Row.label prefixes two
  rw [←retained_lists.2.1]
  exact fun b e => (preserves Row.paid Row.label prefixes b e).symm

set_option maxHeartbeats 16000000 in
theorem three_enough : ThroughThree three := by
  constructor
  · apply prices_ok; decide +kernel
  intro q
  rcases q with _|(_|_) <;> apply prices_ok <;> decide +kernel

theorem four_forever (s : Stages) : Works four s := by
  rw [←retained_lists.2.2.1]
  exact (future_iff ..).mp (trimmed line prefixes).2.1 s

theorem four_enough : ThroughFour four :=
  ⟨⟨four_forever _,fun _ => four_forever _⟩,fun _ _ => four_forever _⟩

/-- A finished row has at least one original parent. -/
theorem parent (xs : List R) (s : Stages) (z : R) :
    z ∈ continueWith line xs s ↔ ∃ x ∈ xs, z ∈ continueWith line [x] s := by
  induction s generalizing xs with
  | nil => simp [continueWith]
  | cons ts rest ih =>
    change z ∈ continueWith line (join line xs ts) rest ↔
      ∃ x ∈ xs, z ∈ continueWith line (join line [x] ts) rest
    rw [ih]
    constructor
    · rintro ⟨y,hy,h⟩
      obtain ⟨x,hx,m⟩ := List.mem_flatMap.mp hy
      exact ⟨x,hx,(ih _).mpr ⟨y,List.mem_flatMap.mpr ⟨x,by simp,m⟩,h⟩⟩
    · rintro ⟨x,hx,w⟩
      obtain ⟨y,hy,e⟩ := (ih _).mp w
      obtain ⟨u,hu,m⟩ := List.mem_flatMap.mp hy
      obtain rfl : u = x := by simpa using hu
      exact ⟨y,List.mem_flatMap.mpr ⟨u,hx,m⟩,e⟩

def can (s : Stages) (b : ℕ) (e : Option ℕ) (x : R) :=
  (continueWith line [x] s).any fun y => decide (y.paid ≤ b ∧ some y.label ≠ e)

theorem can_iff (s : Stages) (b : ℕ) (e : Option ℕ) (xs : List R) :
    has Row.paid Row.label (continueWith line xs s) b e ↔
      ∃ x ∈ xs, can s b e x = true := by
  simp only [has,parent xs s,can,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨y,⟨x,hx,hy⟩,h⟩
    exact ⟨x,hx,y,hy,h⟩
  · rintro ⟨x,hx,y,hy,h⟩
    exact ⟨y,⟨x,hx,hy⟩,h⟩

theorem forced {ys : List R} {s : Stages} (sub : ys ⊆ prefixes) (ok : Works ys s)
    (b : ℕ) (e : Option ℕ) {x : R} (only : prefixes.filter (can s b e) = [x]) :
    x ∈ ys := by
  have yes : x ∈ prefixes.filter (can s b e) := by rw [only];simp
  have inHs := List.mem_filter.mp yes
  obtain ⟨z,hz,possible⟩ := (can_iff s b e ys).mp
    ((ok b e).mp ((can_iff s b e prefixes).mpr ⟨x,inHs⟩))
  have unique : z ∈ prefixes.filter (can s b e) := List.mem_filter.mpr ⟨sub hz,possible⟩
  rw [only] at unique
  rwa [←List.mem_singleton.mp unique]

set_option maxHeartbeats 22000000 in
theorem four_probes :
    prefixes.filter (can [] 0 none) = [row2] ∧
    prefixes.filter (can [] 3 (some 2)) = [row32] ∧
    prefixes.filter (can nextSeven 21 (some 32)) = [row46] ∧
    prefixes.filter (can quiets 11 (some 32)) = [row18] := by decide +kernel

theorem need_two {xs : List R} (h : xs ⊆ prefixes) (ok : Works xs []) :
    row2 ∈ xs ∧ row32 ∈ xs :=
  ⟨forced h ok 0 none four_probes.1,forced h ok 3 (some 2) four_probes.2.1⟩

theorem need_three {xs : List R} (h : xs ⊆ prefixes) (ok : ThroughThree xs) :
    row2 ∈ xs ∧ row32 ∈ xs ∧ row46 ∈ xs :=
  ⟨(need_two h ok.1).1,(need_two h ok.1).2,forced h (ok.2 seven) 21 (some 32) four_probes.2.2.1⟩

theorem need_four {xs : List R} (h : xs ⊆ prefixes) (ok : ThroughFour xs) :
    four ⊆ xs := by
  obtain ⟨a,b,c⟩ := need_three h ok.1
  have u := forced h (ok.2 none none) 11 (some 32) four_probes.2.2.2
  simp [four,a,b,c,u]

theorem minimum_rows (xs : List R) (h : xs ⊆ prefixes) :
    (Works xs [] → 2 ≤ xs.length) ∧ (ThroughThree xs → 3 ≤ xs.length) ∧
    (ThroughFour xs → 4 ≤ xs.length) := by
  refine ⟨fun z => ?_,fun t => ?_,fun f => ?_⟩
  · obtain ⟨a,b⟩ := need_two h z
    exact (by decide : two.Nodup).length_le_of_subset (by simp [two,a,b])
  · obtain ⟨a,b,c⟩ := need_three h t
    exact (by decide : three.Nodup).length_le_of_subset (by simp [three,a,b,c])
  · exact (by decide : four.Nodup).length_le_of_subset (need_four h f)

set_option maxHeartbeats 14000000 in
theorem short_losses :
    prefixes.filter (can nextSeven 21 (some 32)) = [row46] ∧
    (continueWith line two nextSeven).filter (fun r => decide (r.paid ≤ 21)) =
       [⟨50,21,32⟩] ∧
    (continueWith line three quiets).filter (fun r => decide (r.paid ≤ 11)) =
       [⟨32,3,32⟩] ∧
    prefixes.filter (can quiets 11 (some 32)) = [row18] := by decide +kernel

open Lean in
run_cmd do
  let results := [``prices_ok,``retained_lists,``two_now,``three_enough,``four_forever,``four_enough,
    ``parent,``can_iff,``forced,``four_probes,``need_two,``need_three,``need_four,``minimum_rows,``short_losses]
  for c in results do
    let deps ← collectAxioms c
    for ax in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{c} relies on {ax}"
    logInfo m!"{c} | {deps}"
  logInfo m!"{results.length} named staircase results checked."

end PrimeWorkshop.Staircase
