import CleanPeaches.Translation.Permits
import Mathlib.Tactic

/-! Two positive products, one reduced observation. A prime denotes a
registered factor. The statements concern the products, not a physical
process or a grant. -/

namespace Peaches.Pairs

open CleanPeaches CleanPeaches.CorpusReceipt

structure Account where
  blue : ℕ
  green : ℕ
  bpos : 0 < blue
  gpos : 0 < green

def common (x : Account) := x.blue.gcd x.green
def view (x : Account) := (x.blue / common x, x.green / common x)
def mark (x : Account) := x.blue * x.green
def residue (v : ℕ × ℕ) := v.1 * v.2

/-- Which primes entered either product? -/
def used (x : Account) : Set ℕ := {p | p.Prime ∧ p ∣ mark x}

/-- Only the names that disappeared completely from the reduced view. -/
def hidden (x : Account) : Set ℕ := {p | p.Prime ∧ p ∣ common x ∧ ¬p ∣ residue (view x)}

def append (x y : Account) : Account :=
  ⟨x.blue*y.blue, x.green*y.green, Nat.mul_pos x.bpos y.bpos, Nat.mul_pos x.gpos y.gpos⟩

def scale (x : Account) (k : ℕ) (hk : 0 < k) : Account :=
  ⟨k*x.blue,k*x.green,Nat.mul_pos hk x.bpos,Nat.mul_pos hk x.gpos⟩

theorem common_pos (x : Account) : 0 < common x :=
  Nat.gcd_pos_of_pos_left _ x.bpos

theorem restore (x : Account) :
    common x * (view x).1 = x.blue ∧ common x * (view x).2 = x.green :=
  ⟨Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)⟩

theorem reduced (x : Account) : Nat.Coprime (view x).1 (view x).2 :=
  Nat.coprime_div_gcd_div_gcd (common_pos x)

theorem same_view (x : Account) (k : ℕ) (hk : 0 < k) :
    view (scale x k hk) = view x := by
  simp [view,common,scale,Nat.gcd_mul_left,Nat.mul_div_mul_left _ _ hk]

theorem join_cost (x y : Account) :
    common (append x y) = common x * common y *
    Nat.gcd ((view x).1 * (view y).1) ((view x).2 * (view y).2) := by
  rw [← Nat.gcd_mul_left, mul_mul_mul_comm (common x) (common y),
      mul_mul_mul_comm (common x) (common y), (restore x).1, (restore x).2,
      (restore y).1, (restore y).2]
  rfl

def join_view (v w : ℕ × ℕ) : ℕ × ℕ :=
  let a := v.1*w.1
  let b := v.2*w.2
  (a / Nat.gcd a b, b / Nat.gcd a b)

/-- Computing the new net requires no history. -/
theorem join_net (x y : Account) :
    view (append x y) = join_view (view x) (view y) := by
  have h := Nat.mul_pos (common_pos x) (common_pos y)
  unfold join_view
  dsimp only
  conv_lhs => unfold view
  rw [join_cost, show (append x y).blue = (common x * common y)*((view x).1*(view y).1) by
        rw [mul_mul_mul_comm, (restore x).1, (restore y).1]; rfl,
      show (append x y).green = (common x * common y)*((view x).2*(view y).2) by
        rw [mul_mul_mul_comm, (restore x).2, (restore y).2]; rfl]
  rw [Nat.mul_div_mul_left _ _ h, Nat.mul_div_mul_left _ _ h]

theorem split (x : Account) {p : ℕ} (hp : p.Prime) :
    p ∣ mark x ↔ p ∣ residue (view x) ∨ p ∣ common x := by
  have h : mark x = (common x * (view x).1) * (common x * (view x).2) := by
    rw [(restore x).1,(restore x).2]; rfl
  rw [h]
  unfold residue
  simp only [hp.dvd_mul]
  tauto

def readNames (v : ℕ × ℕ) (lost : Set ℕ) :=
  lost ∪ {p : ℕ | p.Prime ∧ p ∣ residue v}

theorem read_all (x : Account) : readNames (view x) (hidden x) = used x := by
  ext p
  change (p.Prime ∧ p ∣ common x ∧ ¬p ∣ residue (view x)) ∨
      (p.Prime ∧ p ∣ residue (view x)) ↔ p.Prime ∧ p ∣ mark x
  by_cases h : p.Prime
  · rw [split x h]; tauto
  · simp [h]

theorem at_view (x y : Account) (h : view x = view y) :
    hidden x = hidden y ↔ used x = used y := by
  constructor
  · intro same
    rw [← read_all x, ← read_all y, h, same]
  · intro same
    ext p
    have hm : p ∈ used x ↔ p ∈ used y := by rw [same]
    change (p.Prime ∧ p ∣ mark x) ↔ (p.Prime ∧ p ∣ mark y) at hm
    unfold hidden
    simp only [Set.mem_ofPred_eq]
    by_cases hp : p.Prime
    · rw [split x hp, split y hp, h] at hm
      rw [h]; tauto
    · simp [hp]

/-- Minimal information in the sense of recoverability for every possible
receipt type. No statement about a particular wire representation. -/
theorem minimal {R : Type} (receipt : Account → R) :
    Decodes view used receipt ↔ Decodes view hidden receipt := by
  rw [decodes_iff,decodes_iff]
  exact ⟨fun ok x y hv hr => (at_view x y hv).mpr (ok x y hv hr),
         fun ok x y hv hr => (at_view x y hv).mp (ok x y hv hr)⟩

theorem join_used (x y : Account) : used (append x y) = used x ∪ used y := by
  ext p
  simp only [used,mark,append,Set.mem_ofPred_eq,Set.mem_union]
  by_cases hp : p.Prime
  · simp only [hp.dvd_mul]; tauto
  · simp [hp]

/-- A hidden prime can reappear in tomorrow's net. Update the set by
union of old names followed by removal of all newly visible names. -/
theorem join_hidden (x y : Account) :
    hidden (append x y) =
    {p | p ∈ readNames (view x) (hidden x) ∪ readNames (view y) (hidden y) ∧
         ¬p ∣ residue (join_view (view x) (view y))} := by
  rw [read_all,read_all,← join_used,← join_net]
  ext p
  simp only [hidden,used,Set.mem_ofPred_eq]
  by_cases hp : p.Prime
  · rw [split _ hp]; tauto
  · simp [hp]

/-- Every subset of fresh registered primes can be hidden behind the same net. -/
theorem prime_in_product {p : ℕ} (hp : p.Prime) (s : Finset ℕ)
    (pr : ∀ q ∈ s, Nat.Prime q) : p ∣ (∏ q ∈ s, q) ↔ p ∈ s := by
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul,
        Nat.prime_dvd_prime_iff_eq hp (pr a (Finset.mem_insert_self ..)),
        ih (fun q hq => pr q (Finset.mem_insert_of_mem hq)), Finset.mem_insert]

theorem scale_seen (x : Account) {p : ℕ} (hp : p.Prime) (fresh : ¬ p ∣ mark x)
    (s : Finset ℕ) (pr : ∀ q ∈ s, Nat.Prime q) (pos : 0 < ∏ q ∈ s, q) :
    p ∈ used (scale x _ pos) ↔ p ∈ s := by
  have absent := mt hp.dvd_mul.mpr fresh
  change p.Prime ∧ p ∣ ((∏ q ∈ s, q)*x.blue)*((∏ q ∈ s, q)*x.green) ↔ _
  simp only [hp.dvd_mul, prime_in_product hp s pr]
  tauto

/-- Even an arbitrary decoder needs this many distinct codes. The price
counts labels while the net, question, and prime registry are shared. -/
theorem label_floor (x : Account) (pool : Finset ℕ)
    (pr : ∀ p ∈ pool, Nat.Prime p) (fresh : ∀ p ∈ pool, ¬p ∣ mark x)
    {n : ℕ} (code : Account → Fin n)
    (ok : ∀ a b, view a = view x → view b = view x → code a = code b →
       ∀ p ∈ pool, (p ∈ used a ↔ p ∈ used b)) :
    2 ^ pool.card ≤ n := by
  let choices := pool.powerset
  have sub (s : ↥choices) : s.val ⊆ pool := Finset.mem_powerset.mp s.property
  have law (s : ↥choices) : ∀ p ∈ s.val, Nat.Prime p := fun p h => pr p (sub s h)
  have pos (s : ↥choices) : 0 < ∏ p ∈ s.val, p :=
    Finset.prod_pos (fun p h => (law s p h).pos)
  let row (s : ↥choices) := scale x _ (pos s)
  have keep (s : ↥choices) : view (row s) = view x := same_view x _ _
  have inj : Function.Injective (fun s => code (row s)) := by
    intro s t eq
    have e := ok _ _ (keep s) (keep t) eq
    apply Subtype.ext
    ext p
    by_cases h : p ∈ pool
    · rw [← scale_seen x (pr p h) (fresh p h) _ (law s) (pos s),
          ← scale_seen x (pr p h) (fresh p h) _ (law t) (pos t)]
      exact e p h
    · exact iff_of_false (fun bad => h (sub s bad)) (fun bad => h (sub t bad))
  simpa [choices,Finset.card_powerset] using Fintype.card_le_of_injective _ inj

/-- A presence bit per requested prime is sufficient. The lower bound
above is attained on any pool disjoint from the original support. -/
theorem label_ceiling (pool : Finset ℕ) :
    ∃ code : Account → Fin (2 ^ pool.card),
      ∀ a b, code a = code b → ∀ p ∈ pool, (p ∈ used a ↔ p ∈ used b) := by
  classical
  have h : Fintype.card ↥pool.powerset = 2 ^ pool.card := by simp
  let pack : Account → ↥pool.powerset := fun a =>
    ⟨pool.filter (fun p => p ∈ used a), Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  let number := Fintype.equivFinOfCardEq h
  refine ⟨fun a => number (pack a), ?_⟩
  intro a b same p hp
  have eq : (pack a).val = (pack b).val := congrArg Subtype.val (number.injective same)
  have both : p ∈ (pack a).val ↔ p ∈ (pack b).val := by rw [eq]
  simpa [pack,hp] using both

/-- Repeating the same provenance token does not introduce another name. -/
theorem copy (x : Account) : used (append x x) = used x := by
  rw [join_used,Set.union_self]

/-- Pairing the same label once on each side keeps the reading even
if the paired label was already present in the reading. -/
theorem pair_trace (x : Account) (k : ℕ) (pos : 0 < k) :
    view (scale x k pos) = view x ∧ common (scale x k pos) = k * common x := by
  exact ⟨same_view _ _ _,Nat.gcd_mul_left ..⟩

/-- For a chosen reading question, the retained bit is one of the names.
A visible six alone cannot say whether Five was present. -/
def direct : Account := ⟨6,1,by decide,by decide⟩
def visit : Account := ⟨30,5,by decide,by decide⟩

theorem missing_five :
    Layer.OpenAt view (fun _ => ()) (fun x => 5 ∈ used x) visit ∧
    ¬Decodes view (fun x => 5 ∈ used x) (fun _ => ()) := by
  apply Layer.that_does_not_follow (y := direct)
  · decide
  · rfl
  · change (5:ℕ).Prime ∧ 5 ∣ (30:ℕ)*5
    decide
  · change ¬((5:ℕ).Prime ∧ 5 ∣ (6:ℕ)*1)
    decide

/-- Both terms have the same counts. A report about the later event
cannot be recovered even after restoring the two original products. -/
inductive Stroke | blue | green deriving DecidableEq
open Stroke

def totals (x : Stroke × Stroke) : Account :=
  let step : Stroke → Account
    | blue => ⟨5,1,by decide,by decide⟩
    | green => ⟨1,5,by decide,by decide⟩
  append (step x.1) (step x.2)

theorem order_lost : ¬ Decodes totals Prod.snd (fun _ => ()) := by
  intro ok
  have bad := (decodes_iff ..).mp ok (blue,green) (green,blue) rfl rfl
  cases bad

/-- The hidden-name summary forgets paired uses of an already visible
prime. The full greatest common divisor distinguishes these two rows. -/
theorem visible_pair :
    ∃ a b, view a = view b ∧ hidden a = hidden b ∧ common a ≠ common b := by
  let b := scale direct 2 (by decide)
  have v : view direct = view b := (same_view _ _ _).symm
  refine ⟨direct,b,v,(at_view _ _ v).mpr ?_,by decide⟩
  ext p
  change (p.Prime ∧ p ∣ 6 * 1) ↔ (p.Prime ∧ p ∣ 12 * 2)
  by_cases h : p.Prime
  · rw [show 6 * 1 = 2*3 by decide,show 12*2 = 2*(2*(2*3)) by decide]
    simp only [h.dvd_mul]
    tauto
  · simp [h]

open Lean in
run_cmd do
  let checked := [``common_pos,``restore,``reduced,``same_view,``join_cost,``join_net,
    ``split,``read_all,``at_view,``minimal,``join_used,``join_hidden,``prime_in_product,
    ``scale_seen,``label_floor,``label_ceiling,``copy,``pair_trace,``missing_five,
    ``order_lost,``visible_pair]
  for c in checked do
    let deps ← collectAxioms c
    for ax in deps do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{c} relies on {ax}"
    logInfo m!"{c} | {deps}"
  logInfo m!"{checked.length} named results checked."

end Peaches.Pairs
