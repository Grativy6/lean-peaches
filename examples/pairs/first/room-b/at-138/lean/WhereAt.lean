import Adaptive

/- If a pair was lost at 138, which split lost it? -/
namespace WhereAt
open AtCenter Adaptive
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option Elab.async false

abbrev Row := ℕ × ℕ × ℕ
def words : List Row := [
  (8, 9, 187),
  (8, 9, 206),
  (8, 9, 315),
  (8, 9, 334),
  (9, 11, 1102),
  (9, 11, 1614),
  (9, 10, 571),
  (10, 13, 78),
  (10, 13, 6222),
  (11, 15, 10318),
  (11, 15, 18510),
  (12, 17, 26702),
  (12, 17, 59470),
  (13, 18, 125006),
  (70, 76, 26589047229808068520014),
  (70, 76, 45478513161286649374798),
  (70, 76, 64367979092765230229582),
  (72, 74, 1745151667409802762299),
  (72, 74, 6467518150279447975995),
  (72, 74, 15912251116018738403387)]

def hit (x : ℕ) (a : Row) := low a.2.1 x = a.2.2
def atLoss (x q : ℕ) := 8 ≤ q ∧ reports x q 2

theorem matchesWord (x q : ℕ) : atLoss x q ↔ ∃ a ∈ words, a.1 = q ∧ hit x a := by
  have p : atLoss x q ↔ Found x q := by
    constructor
    · exact fun ⟨h,r⟩ => (pay x q h).mp r
    · intro t
      have a : 8 ≤ q := by simp only [Found, either, cell, noRow] at t; grind
      exact ⟨a, (pay _ _ a).mpr t⟩
  rw [p]
  simp [words,hit,low,Found,either,cell,noRow]

def sees (l : List ℕ) (x y : ℕ) := ∀ i ∈ l, x.testBit i = y.testBit i
def valid (s : ℕ → Prop) (l : List ℕ) :=
  ∀ x y, s x → s y → sees l x y → ∀ q r, atLoss x q → atLoss y r → q = r
def certain (l : List ℕ) (x : ℕ) :=
  ∀ y, sees l x y → ∀ q r, atLoss x q → atLoss y r → q = r

/-- A leaf is correct when at most one answer remains under the promise. -/
inductive Can : (ℕ → Prop) → ℕ → Prop where
  | done {s d} (h : valid s []) : Can s d
  | ask {s d} (i : ℕ) (a : Can (fun x : ℕ => s x ∧ x.testBit i = false) d)
      (b : Can (fun x : ℕ => s x ∧ x.testBit i = true) d) : Can s (d+1)

theorem follow {s : ℕ → Prop} {d : ℕ} {l : List ℕ} (size : l.length ≤ d) (h : valid s l) :
    Can s d := by
  induction l generalizing s d with
  | nil => exact .done h
  | cons i l ih =>
    cases d with
    | zero => simp at size
    | succ d =>
      have go (b : Bool) : Can (fun x : ℕ => s x ∧ x.testBit i = b) d := by
        apply ih (by simpa using size)
        intro x y a c g
        apply h x y a.1 c.1
        intro j m
        rcases List.mem_cons.mp m with rfl|m
        · exact a.2.trans c.2.symm
        exact g j m
      exact .ask i (go false) (go true)

theorem track {s : ℕ → Prop} {d : ℕ} (h : Can s d) (x : ℕ) (hx : s x) :
    ∃ l : List ℕ, l.length ≤ d ∧ ∀ y, s y → sees l x y →
      ∀ q r, atLoss x q → atLoss y r → q = r := by
  induction h with
  | done h => exact ⟨[],by simp,fun y sy => h x y hx sy⟩
  | @ask s d i a b ia ib =>
    have go (v : Bool) (r : x.testBit i = v)
        (u : s x ∧ x.testBit i = v → ∃ l : List ℕ, l.length ≤ d ∧ ∀ y : ℕ,
         s y ∧ y.testBit i = v → sees l x y → ∀ q r, atLoss x q → atLoss y r → q = r) :
        ∃ l : List ℕ, l.length ≤ d+1 ∧ ∀ y, s y → sees l x y →
          ∀ q r, atLoss x q → atLoss y r → q = r := by
      obtain ⟨l,w,c⟩ := u ⟨hx,r⟩
      refine ⟨i::l, by simpa, ?_⟩
      intro y sy e
      exact c y ⟨sy,(e i (by simp)).symm.trans r⟩ (fun j m => e j (by simp [m]))
    cases e : x.testBit i
    · exact go _ e ia
    · exact go _ e ib

def nine : List ℕ := [7,8,10,11,12,13,14,16,17]
def three : List ℕ := [7,8,9]
def ten : List ℕ := 9 :: nine
def eleven : List ℕ := 0 :: ten

def split (l : List ℕ) (a b : Row) : Bool := a.1 == b.1 || l.any (fun i =>
  decide (i < a.2.1) && decide (i < b.2.1) && (a.2.2.testBit i != b.2.2.testBit i))

theorem readBit {x : ℕ} {a : Row} (u : hit x a) (i : ℕ) (h : i < a.2.1) :
    a.2.2.testBit i = x.testBit i := by
  unfold hit low at u
  rw [← u,Nat.testBit_mod_two_pow];simp [h]

theorem audit (p : Row → Bool) (l : List ℕ) (s : ℕ → Prop)
    (ok : ∀ x a, a ∈ words → hit x a → s x → p a = true)
    (test : (words.filter p).all (fun a => (words.filter p).all (fun b => split l a b)) = true) :
    valid s l := by
  intro x y sx sy e q r h t
  obtain ⟨a,u,rfl,wa⟩ := (matchesWord _ _).mp h
  obtain ⟨b,v,rfl,wb⟩ := (matchesWord _ _).mp t
  have z := List.all_eq_true.mp (List.all_eq_true.mp test a
    (List.mem_filter.mpr ⟨u,ok x a u wa sx⟩)) b (List.mem_filter.mpr ⟨v,ok y b v wb sy⟩)
  simp only [split,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,bne_iff_ne] at z
  rcases z with z|⟨i,m,⟨w,f⟩,g⟩
  · exact z
  exact False.elim (g ((readBit wa i w).trans ((e i m).trans (readBit wb i f).symm)))

def parity (v : Bool) (a : Row) := a.2.2.testBit 0 == v

theorem first (x : ℕ) (a : Row) (u : a ∈ words) (w : hit x a) (v : Bool) (e : x.testBit 0 = v) :
    parity v a = true := by
  have m : words.all (fun a => decide (0 < a.2.1)) = true := by decide
  exact beq_iff_eq.mpr ((readBit w 0 (of_decide_eq_true (List.all_eq_true.mp m a u))).trans e)

theorem menu : valid (fun _ => True) eleven := by
  apply audit (fun _ => true) _ _ (by intros; rfl)
  decide +kernel

theorem route : Can (fun _ => True) 10 := by
  apply Can.ask 0
  · apply follow (l:=nine) (by decide)
    apply audit (parity false) _ _ (fun x a u w e => first x a u w _ e.2)
    decide +kernel
  · apply follow (l:=three) (by decide)
    apply audit (parity true) _ _ (fun x a u w e => first x a u w _ e.2)
    decide +kernel

def A : ℕ := 26589047229808068520014
def U : ℕ := 1745151667409802762299
def check (x q : ℕ) := words.any (fun a => a.1 == q && (low a.2.1 x == a.2.2))
theorem ok (x q : ℕ) : check x q = true ↔ atLoss x q := by
  rw [matchesWord]
  simp [check,hit]

theorem forceOne (x q r i : ℕ) (l : List ℕ) (g : certain l x)
    (a : atLoss x q) (b : atLoss (turn i x) r) (u : q ≠ r) : i ∈ l := by
  by_contra d
  exact u (g _ (fun j m => (outside i j x (fun e => d (e.symm ▸ m))).symm) q r a b)

theorem mandatory (l : List ℕ) (g : certain l A) : nine ⊆ l := by
  have w : nine.all (fun i => [8,9,10,11,12,13].any (check (turn i A))) = true := by decide +kernel
  intro i t
  obtain ⟨q,m,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp w i t)
  apply forceOne A 70 q i l g ((ok A 70).mp (by decide +kernel)) ((ok _ _).mp h)
  simp at m
  omega

theorem more (x y q r : ℕ) (t l : List ℕ) (g : certain l x)
    (a : atLoss x q) (b : atLoss y r) (u : q ≠ r) (n : t.Nodup)
    (s : t ⊆ l) (h : sees t x y) : t.length+1 ≤ l.length := by
  have w : ∃ i ∈ l, i ∉ t := by
    by_contra! z
    exact u (g y (fun j m => h j (z j m)) q r a b)
  obtain ⟨i,m,v⟩ := w
  have c : i::t ⊆ l := by
    intro j r
    rcases List.mem_cons.mp r with rfl|r
    · exact m
    exact s r
  exact (List.nodup_cons.mpr ⟨v,n⟩).length_le_of_subset c

theorem localCost (l : List ℕ) (g : certain l A) : 10 ≤ l.length := by
  apply more A (A ^^^ 629) 70 9 nine l g ((ok A 70).mp (by decide +kernel))
    ((ok _ _).mp (by decide +kernel)) (by decide) (by decide) (mandatory l g)
  intro j m
  simp [nine] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem needTen (d : ℕ) (p : Can (fun _ => True) d) : 10 ≤ d := by
  obtain ⟨l,w,h⟩ := track p A trivial
  exact (localCost l (fun y => h y trivial)).trans w

theorem needEleven (l : List ℕ) (g : valid (fun _ => True) l) : 11 ≤ l.length := by
  have a : certain l A := fun y => g A y trivial trivial
  have b : certain l U := fun y => g U y trivial trivial
  have w := mandatory l a
  have r : 9 ∈ l := forceOne U 72 9 9 l b ((ok _ _).mp (by decide +kernel))
    ((ok _ _).mp (by decide +kernel)) (by decide)
  have s : ten ⊆ l := by
    intro j m
    rcases List.mem_cons.mp m with rfl|m
    · exact r
    exact w m
  apply more U (U ^^^ 117) 72 10 ten l b ((ok _ _).mp (by decide +kernel))
    ((ok _ _).mp (by decide +kernel)) (by decide) (by decide) s
  intro j m
  simp [ten,nine] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end WhereAt
