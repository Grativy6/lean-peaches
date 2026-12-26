import RunNames

/-! A frozen register. Each short name has a numeric index in the supplied
    dictionary. The stored mark depends only on the module. -/
namespace Scope
open RunNames

inductive Shop where
  | names | quotes | printer | quota | lamp | marks | last
open Shop
abbrev Book := Shop → List Nat
abbrev Mark := Shop → Nat
def allShop (p : Shop → Prop) := ∀ x, p x
def allBook (p : Book → Prop) := ∀ t, p t
def allMark (p : Mark → Prop) := ∀ f, p f
def someMark (p : Mark → Prop) := ∃ f, p f
def eqShop (x y : Shop) := x = y
def either (p q : Prop) := p ∨ q
def catalog : Book
  | names => [1, 2, 5, 7, 8, 10, 11, 13, 16, 19, 21, 25, 32, 34, 35, 43, 46, 47, 48, 50, 54, 55, 57, 59]
  | quotes => [0, 4, 29, 31, 39, 42, 45, 62, 67]
  | printer => [6, 9, 17, 20, 30, 33, 38, 60]
  | quota => [9, 15, 17, 20, 24, 38, 40, 43, 49, 61]
  | lamp => [3, 12, 14, 22, 23, 26, 36, 56, 65]
  | marks => [17, 18, 27, 37, 41, 44, 58, 64, 66]
  | last => [4, 16, 28, 51, 52, 53, 63, 68]
def palette : Mark
  | names => 1
  | quotes => 1
  | printer => 1
  | quota => 0
  | lamp => 0
  | marks => 2
  | last => 0
def lookup (k : Nat) (xs : List Nat) := xs.contains k
def intersects (xs ys : List Nat) := xs.any fun k => lookup k ys
def matchOnly (t : Book) (f : Mark) (k label : Nat) (x : Shop) :=
  [names,quotes,printer,quota,lamp,marks,last].filter
    (fun y => lookup k (t y) && sameN (f y) label) = [x]

def Readable : Book → Mark → Prop :=
fun t code => allShop (fun x => allN (fun k => implies (eqB (lookup k (t x)) lit)
  (matchOnly t code k (code x) x)))

def Separates : Book → Mark → Prop :=
fun t code => allShop (fun x => allShop (fun y =>
  implies (eqB (intersects (t x) (t y)) lit)
    (implies (eqN (code x) (code y)) (eqShop x y))))

def Budget : Nat → Mark → Prop :=
fun slots code => allShop (fun x => ltN (code x) slots)

def FitsBook : Nat → Prop :=
fun slots => someMark (fun code => both (Budget slots code) (Readable catalog code))

def ReadLaw : Prop :=
allBook (fun t => allMark (fun code => iffP (Readable t code) (Separates t code)))

def ColorLaw : Prop :=
both (Budget three palette) (Readable catalog palette)

def PriceLaw : Prop :=
allN (fun slots => iffP (FitsBook slots) (leN three slots))

def BitsLaw : Prop :=
both (FitsBook (power two)) (deny (FitsBook (power one)))

def Owner : Nat → Nat → Nat → Nat → Prop :=
fun n i j x => both (ltN i j) (both (ltN j n) (either (eqN x i) (eqN x j)))

def Consistent : Nat → (Nat → Nat) → Prop :=
fun n tag => allN (fun i => allN (fun j => allN (fun x => allN (fun y =>
  implies (Owner n i j x) (implies (Owner n i j y)
    (implies (eqN (tag x) (tag y)) (eqN x y)))))))

def EdgeLaw : Prop :=
allN (fun n => allMap (fun code => iffP (Consistent n code) (Separate n code)))

def LocalCode : Nat → Nat → Bool :=
fun i x => sameN x i

def LocalLaw : Prop :=
allN (fun n => allN (fun i => allN (fun j => allN (fun x => allN (fun y =>
  implies (Owner n i j x) (implies (Owner n i j y)
    (implies (eqB (LocalCode i x) (LocalCode i y)) (eqN x y))))))))

def NecessityLaw : Prop :=
allN (fun n => allN (fun i => allN (fun j => implies (ltN i j) (implies (ltN j n)
  (both (both (Owner n i j i) (Owner n i j j)) (neN i j))))))

def GlobalLaw : Prop :=
allN (fun n => allN (fun slots =>
  iffP (someMap (fun code => both (Fits n slots code) (Consistent n code))) (leN n slots)))

private theorem overlap (xs ys : List Nat) :
    intersects xs ys = true ↔ ∃ k, lookup k xs = true ∧ lookup k ys = true := by
  simp [intersects,lookup]

private theorem exact_pick {t : Book} {f : Mark} {x : Shop} {k : Nat}
    (seen : lookup k (t x) = true) (h : Separates t f) :
    matchOnly t f k (f x) x := by
  have test (y : Shop) :
      (lookup k (t y) && sameN (f y) (f x)) = true ↔ y = x := by
    rw [Bool.and_eq_true]
    unfold sameN
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨m,e⟩
      exact h _ _ ((overlap _ _).mpr ⟨k,m,seen⟩) e
    · rintro rfl
      exact ⟨seen,rfl⟩
  unfold matchOnly
  cases x <;> simp [test]

theorem read_law : ReadLaw := by
  intro t f
  constructor
  · intro h x y matchHit eq
    obtain ⟨k,u,v⟩ := (overlap _ _).mp matchHit
    have ex := h x k u
    have ey := h y k v
    unfold matchOnly at ex ey
    unfold eqN at eq
    rw [eq] at ex
    exact (List.cons.inj (ex.symm.trans ey)).1
  · exact fun h x k a => exact_pick a h

theorem color_law : ColorLaw := by
  constructor
  · intro x
    unfold ltN
    cases x <;> decide
  · apply (read_law _ _).mpr
    intro x y h eq
    cases x <;> cases y <;> first | rfl | (cases eq <;> cases h)

theorem price_law : PriceLaw := by
  intro slots
  constructor
  · rintro ⟨f,b,h⟩
    have e := (read_law catalog f).mp h
    have a : f printer ≠ f quota := fun same => by cases (e printer quota rfl same)
    have c : f printer ≠ f marks := fun same => by cases (e printer marks rfl same)
    have d : f quota ≠ f marks := fun same => by cases (e quota marks rfl same)
    have i : f printer < slots := b _
    have j : f quota < slots := b _
    have k : f marks < slots := b _
    change 3 ≤ slots
    omega
  · intro h
    exact ⟨palette,fun x => Nat.lt_of_lt_of_le (color_law.1 x) h,color_law.2⟩

theorem bits_law : BitsLaw := by
  exact ⟨(price_law _).mpr (show 3 ≤ 4 by decide),
    fun h => (show ¬3 ≤ 2 by decide) ((price_law _).mp h)⟩

theorem edge_law : EdgeLaw := by
  intro n f
  constructor
  · intro h x y hx hy e
    rcases Nat.lt_trichotomy x y with low|same|high
    · exact h x y x y ⟨low,hy,.inl rfl⟩ ⟨low,hy,.inr rfl⟩ e
    · exact same
    · exact h y x x y ⟨high,hx,.inr rfl⟩ ⟨high,hx,.inl rfl⟩ e
  · intro h i j x y a b e
    have inside (z : Nat) (m : Owner n i j z) : z < n := by
      unfold Owner ltN eqN both either at m
      omega
    exact h x y (inside x a) (inside y b) e

theorem local_law : LocalLaw := by
  intro n i j x y a b e
  have d : x = i ↔ y = i := by
    unfold LocalCode sameN eqB at e
    simp only [decide_eq_decide] at e
    exact e
  unfold Owner both either eqN at a b
  unfold eqN
  omega

theorem necessity_law : NecessityLaw := by
  intro n i j a b
  exact ⟨⟨⟨a,b,.inl rfl⟩,⟨a,b,.inr rfl⟩⟩,Nat.ne_of_lt a⟩

theorem global_law : GlobalLaw := by
  intro n slots
  constructor
  · rintro ⟨code,space,h⟩
    exact (capacity_law n slots).mp
      ⟨code,space,(label_law n code).mpr ((edge_law n code).mp h)⟩
  · intro h
    obtain ⟨code,space,e⟩ := (capacity_law n slots).mpr h
    exact ⟨code,space,(edge_law n code).mpr ((label_law n code).mp e)⟩

end Scope
