import Std

/-!
# Every Timestamp

Question and framing by Chris Pang. Formalization by Hearthline (ChatGPT).

There are n explanations E and n penalties P. All times are distinct. Number
each kind separately, starting at zero. The rank r i gives the number of E's
strictly before P i. This describes the entire word, including trailing E's.
The unknown bijection f sends P i to E (f i). The penalty came first exactly
when r i ≤ f i. No restrictions on the hidden pairing are assumed.
-/
set_option autoImplicit false

namespace EveryTimestamp

def bit (p : Prop) [Decidable p] : Nat := if p then 1 else 0

def total : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => total n f + f n

private theorem add_le {n : Nat} {a b c d : Nat → Nat}
    (h : ∀ i, i < n → a i + b i ≤ c i + d i) :
    total n a + total n b ≤ total n c + total n d := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have h₀ := ih fun i hi => h i (by omega)
    have h₁ := h n (by omega)
    simp only [total]
    omega

private theorem add_eq {n : Nat} {a b c d : Nat → Nat}
    (h : ∀ i, i < n → a i + b i = c i + d i) :
    total n a + total n b = total n c + total n d :=
  Nat.le_antisymm (add_le fun i hi => by rw [h i hi]; omega) (add_le fun i hi => by rw [h i hi]; omega)

private theorem zeros (n : Nat) : total n (fun _ => 0) = 0 := by
  induction n <;> simp_all [total]

private theorem ones (n : Nat) : total n (fun _ => 1) = n := by
  induction n <;> simp_all [total]

private theorem initial (n m : Nat) : total n (fun i => bit (i < m)) = min n m := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, ih]
    unfold bit
    split <;> omega

private theorem congr_total {n : Nat} {a b : Nat → Nat}
    (h : ∀ i, i < n → a i = b i) : total n a = total n b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, ih (fun i hi => h i (by omega)), h n (by omega)]

/-- Number of penalties mapped into the first b explanation slots. -/
def below (n : Nat) (f : Nat → Nat) (b : Nat) := total n fun i => bit (f i < b)

/-- Each penalty has an in-range mate and each explanation occurs exactly once. -/
def Matching (n : Nat) (f : Nat → Nat) : Prop :=
  (∀ i, i < n → f i < n) ∧ (∀ j, j < n → total n (fun i => bit (f i = j)) = 1)

private theorem next_slot (n : Nat) (f : Nat → Nat) (b : Nat) :
    below n f b + total n (fun i => bit (f i = b)) = below n f (b+1) := by
  unfold below
  have h : total n (fun i => bit (f i < b)) + total n (fun i => bit (f i = b)) =
      total n (fun i => bit (f i < b+1)) + total n (fun _ => 0) := by
    apply add_eq
    intro i _
    unfold bit
    repeat' first | split | omega
  simpa only [zeros, Nat.add_zero] using h

theorem matching_iff (n : Nat) (f : Nat → Nat) :
    Matching n f ↔ (∀ i, i < n → f i < n) ∧ (∀ b, b ≤ n → below n f b = b) := by
  constructor
  · rintro ⟨hr, hu⟩
    refine ⟨hr, ?_⟩
    intro b hb
    induction b with
    | zero => simp [below, bit, zeros]
    | succ b ih => rw [← next_slot, ih (by omega), hu b (by omega)]
  · rintro ⟨hr, hc⟩
    refine ⟨hr, ?_⟩
    intro j hj
    have h := next_slot n f j
    rw [hc j (by omega), hc (j+1) hj] at h
    omega

/-- Rank encoding of an arbitrary order of n events of each kind. -/
structure Order (n : Nat) where
  r : Nat → Nat
  bound : ∀ i, i < n → r i ≤ n
  sorted : ∀ i j, i ≤ j → j < n → r i ≤ r j

variable {n : Nat}

/-- A prefix with exactly p penalties and e explanations. -/
def Cut (t : Order n) (p e : Nat) : Prop :=
  p ≤ n ∧ e ≤ n ∧ (∀ i, i < p → t.r i ≤ e) ∧ (∀ i, p ≤ i → i < n → e ≤ t.r i)

/-- Prefix inequalities written without signed subtraction. -/
def Fits (t : Order n) (k : Nat) : Prop :=
  ∀ p e, Cut t p e → p ≤ e + k ∧ e + k ≤ p + n

def score (t : Order n) (f : Nat → Nat) : Nat :=
  total n fun i => bit (t.r i ≤ f i)

def Possible (t : Order n) (k : Nat) : Prop :=
  ∃ f, Matching n f ∧ score t f = k

private theorem local_bounds {t : Order n} {p e : Nat} (h : Cut t p e)
    {i : Nat} (hi : i < n) (j : Nat) :
    bit (i < p) ≤ bit (j < e) + bit (t.r i ≤ j) ∧
    bit (j < e) + bit (t.r i ≤ j) ≤ bit (i < p) + 1 := by
  by_cases he : i < p
  · have := h.2.2.1 i he
    unfold bit
    repeat' first | split | omega
  · have := h.2.2.2 i (by omega) hi
    unfold bit
    repeat' first | split | omega

theorem necessary (t : Order n) (f : Nat → Nat) (hf : Matching n f) :
    Fits t (score t f) := by
  intro p e hp
  have hcut := hp
  obtain ⟨hp, he, _, _⟩ := hp
  have hc := ((matching_iff n f).mp hf).2 e he
  unfold below at hc
  have h₁ : total n (fun i => bit (i < p)) + total n (fun _ => 0) ≤
      total n (fun i => bit (f i < e)) + score t f := by
    apply add_le
    intro i hi
    exact (local_bounds hcut hi (f i)).1
  have h₂ : total n (fun i => bit (f i < e)) + score t f ≤
      total n (fun i => bit (i < p)) + total n (fun _ => 1) := by
    apply add_le
    intro i hi
    exact (local_bounds hcut hi (f i)).2
  rw [zeros, hc, initial] at h₁
  rw [ones, hc, initial] at h₂
  omega

/-- A single cyclic shift supplies a matching for every feasible score. -/
def shift (n k i : Nat) := if i < k then n - k + i else i - k

theorem shift_matching {k : Nat} (hk : k ≤ n) : Matching n (shift n k) := by
  apply (matching_iff n _).mpr
  constructor
  · intro i hi
    unfold shift
    split <;> omega
  intro b hb
  have h : below n (shift n k) b + total n (fun i => bit (i < k)) =
      total n (fun i => bit (i < b - (n-k))) + total n (fun i => bit (i < b+k)) := by
    apply add_eq
    intro i hi
    unfold bit shift
    repeat' first | split | omega
  rw [initial, initial, initial] at h
  omega

theorem shift_witness (t : Order n) {k : Nat} (h : Fits t k) :
    Matching n (shift n k) ∧ ∀ i, i < n → (t.r i ≤ shift n k i ↔ i < k) := by
  have h₀ := h 0 0 ⟨by omega, by omega, by intros; omega, by intros; omega⟩
  refine ⟨shift_matching (by omega), ?_⟩
  intro i hi
  have h₁ := h i (t.r i) ⟨by omega, t.bound i hi,
    fun j hj => t.sorted j i (by omega) hi, fun j hj hn => t.sorted i j hj hn⟩
  have h₂ := h (i+1) (t.r i) ⟨hi, t.bound i hi,
    fun j hj => t.sorted j i (by omega) hi, fun j hj hn => t.sorted i j (by omega) hn⟩
  unfold shift
  split <;> omega

theorem sufficient (t : Order n) {k : Nat} (h : Fits t k) :
    Matching n (shift n k) ∧ score t (shift n k) = k := by
  obtain ⟨hm, hs⟩ := shift_witness t h
  have h₀ := h 0 0 ⟨by omega, by omega, by intros; omega, by intros; omega⟩
  refine ⟨hm, ?_⟩
  unfold score
  calc
    _ = total n (fun i => bit (i < k)) := by
      apply congr_total
      intro i hi
      simp only [bit, hs i hi]
    _ = k := by rw [initial]; omega

/-- The exact count, for any interleaving. Includes n = 0. -/
theorem possible_iff (t : Order n) (k : Nat) : Possible t k ↔ Fits t k := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact necessary t f hf
  · exact fun h => ⟨shift n k, sufficient t h⟩

/-! ### Inspections of individual links -/

private theorem plus (m : Nat) (a b : Nat → Nat) :
    total m (fun i => a i + b i) = total m a + total m b := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [total, ih]
    omega

private theorem mono_sum {m : Nat} {a b : Nat → Nat} (h : ∀ i, i < m → a i ≤ b i) :
    total m a ≤ total m b := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih => exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h m (by omega))

private theorem delta {i : Nat} (hi : i < n) : total n (fun j => bit (j = i)) = 1 :=
  (shift_matching (n := n) (k := 0) (by omega)).2 i hi

private theorem scale (m c : Nat) (a : Nat → Nat) :
    total m (fun i => c * a i) = c * total m a := by
  induction m with
  | zero => simp [total]
  | succ m ih => rw [total, ih, total, Nat.mul_add]

theorem sum_matching {f : Nat → Nat} (hf : Matching n f) (s : Nat → Nat) :
    total n (fun i => s (f i)) = total n s := by
  have part : ∀ j, j ≤ n → total n (fun i => if f i < j then s (f i) else 0) = total j s := by
    intro j hj
    induction j with
    | zero => simp [zeros, total]
    | succ j ih =>
      have h : total n (fun i => if f i < j+1 then s (f i) else 0) =
          total n (fun i => (if f i < j then s (f i) else 0) + s j * bit (f i = j)) := by
        apply congr_total
        intro i _
        by_cases h : f i = j
        · simp [h, bit]
        · have e : f i < j+1 ↔ f i < j := by omega
          simp [e, bit, h]
      rw [h, plus, ih (by omega), scale n (s j) (fun i => bit (f i = j)),
        hf.2 j hj, Nat.mul_one, total]
  rw [← part n (by omega)]
  apply congr_total
  intro i hi
  simp [hf.1 i hi]

/-- A plan selects penalties and explanations separately. -/
structure Plan where
  pen : Nat → Bool
  exp : Nat → Bool

def cost (n : Nat) (s : Plan) :=
  total n (fun i => bit (s.pen i)) + total n (fun j => bit (s.exp j))

def touched (s : Plan) (f : Nat → Nat) (i : Nat) := s.pen i || s.exp (f i)

/-- g agrees with every answer to the indicated questions about f. -/
def Agrees (n : Nat) (s : Plan) (f g : Nat → Nat) :=
  ∀ i, i < n → touched s f i = true → g i = f i

theorem touched_le {f : Nat → Nat} (hf : Matching n f) (s : Plan) :
    total n (fun i => bit (touched s f i)) ≤ cost n s := by
  unfold cost
  rw [← sum_matching hf (fun j => bit (s.exp j)), ← plus]
  apply mono_sum
  intro i _
  unfold touched bit
  cases s.pen i <;> cases s.exp (f i) <;> decide

private theorem unique_slot {f : Nat → Nat} (hf : Matching n f) {i j : Nat}
    (hi : i < n) (hj : j < n) (he : f i = f j) : i = j := by
  apply Classical.byContradiction
  intro hn
  have h : total n (fun x => bit (x = i) + bit (x = j)) ≤
      total n (fun x => bit (f x = f j)) := by
    apply mono_sum
    intro x _
    by_cases h : x = i
    · simp [h, hn, he, bit]
    by_cases h' : x = j
    · simp [h', Ne.symm hn, bit]
    simp [h, h', bit]
  rw [plus, delta hi, delta hj, hf.2 _ (hf.1 j hj)] at h
  omega

private theorem find_slot {f : Nat → Nat} (hf : Matching n f) {b : Nat} (hb : b < n) :
    ∃ j, j < n ∧ f j = b := by
  apply Classical.byContradiction
  intro h
  have h₀ : total n (fun j => bit (f j = b)) = total n (fun _ => 0) := by
    apply congr_total
    intro j hj
    have : f j ≠ b := fun he => h ⟨j, hj, he⟩
    simp [bit, this]
  rw [hf.2 b hb, zeros] at h₀
  omega

def exchange (i j x : Nat) := if x = i then j else if x = j then i else x

private theorem exchanged {g : Nat → Nat} (hg : Matching n g) {i j : Nat}
    (hi : i < n) (hj : j < n) : Matching n (fun x => g (exchange i j x)) := by
  have hs : Matching n (exchange i j) := by
    constructor
    · intro x hx
      unfold exchange
      repeat' first | split | assumption
    intro y hy
    have hy' : exchange i j y < n := by unfold exchange; repeat' first | split | assumption
    rw [← delta hy']
    apply congr_total
    intro x _
    have eq : exchange i j x = y ↔ x = exchange i j y := by
      unfold exchange
      repeat' first | split | omega
    simp only [bit, eq]
  exact ⟨fun x hx => hg.1 _ (hs.1 x hx), fun b hb =>
    (sum_matching hs (fun x => bit (g x = b))).trans (hg.2 b hb)⟩

/-- Exchanging any two mates loses at most one penalty-first pair. -/
theorem swap_loss (t : Order n) (g : Nat → Nat) {i j : Nat}
    (hi : i < n) (hj : j < n) :
    score t g ≤ score t (fun x => g (exchange i j x)) + 1 := by
  unfold score
  by_cases h : g i ≤ g j
  · rw [← delta hj, ← plus]
    apply mono_sum
    intro x _
    by_cases hx : x = j
    · simp only [hx, bit, ite_true]
      repeat' first | split | omega
    by_cases hx' : x = i
    · simp only [hx', exchange, ite_true, bit]
      repeat' first | split | omega
    simp [exchange, hx, hx', bit]
  · rw [← delta hi, ← plus]
    apply mono_sum
    intro x _
    by_cases hx : x = i
    · simp only [hx, bit, ite_true]
      repeat' first | split | omega
    by_cases hx' : x = j
    · have hji : j ≠ i := by omega
      simp only [hx', exchange, ite_eq_right hji, ite_true, bit]
      repeat' first | split | omega
    simp [exchange, hx, hx', bit]

private theorem force_prefix (t : Order n) (s : Plan) {f g : Nat → Nat}
    (hf : Matching n f) (hg : Matching n g) (m : Nat) (hm : m ≤ n) :
    ∃ u, Matching n u ∧ (∀ i, i < m → touched s f i = true → u i = f i) ∧
      score t g ≤ score t u + total m (fun i => bit (touched s f i)) := by
  induction m with
  | zero => exact ⟨g, hg, by intros; omega, by simp [total]⟩
  | succ m ih =>
    obtain ⟨u, hu, hold, hscore⟩ := ih (by omega)
    rw [total]
    by_cases h : touched s f m = true
    · obtain ⟨j, hj, he⟩ := find_slot hu (hf.1 m hm)
      refine ⟨fun x => u (exchange m j x), exchanged hu hm hj, ?_, ?_⟩
      · intro i hi hit
        by_cases hh : i = m
        · simp [hh, exchange, he]
        have hi' := hold i (by omega) hit
        have hn : i ≠ j := by
          intro hij
          have eq := unique_slot hf (i := i) (j := m) (by omega) hm
            (by rw [← hi', hij, he])
          exact hh eq
        simp [exchange, hh, hn, hi']
      · have hl := swap_loss t u hm hj
        rw [show bit (touched s f m) = 1 from by simp [bit, h]]
        omega
    · refine ⟨u, hu, ?_, by omega⟩
      intro i hi he
      have hne : i ≠ m := by intro h'; subst i; contradiction
      exact hold i (by omega) he

/-- Answer *any* chosen set of inspections from f. An alternative can preserve
all these answers while losing at most one point per inspected link from g. -/
theorem force_answers (t : Order n) (s : Plan) {f g : Nat → Nat}
    (hf : Matching n f) (hg : Matching n g) :
    ∃ u, Matching n u ∧ Agrees n s f u ∧ score t g ≤ score t u + cost n s := by
  obtain ⟨u, hu, ha, hs⟩ := force_prefix t s hf hg n (by omega)
  exact ⟨u, hu, ha, Nat.le_trans hs (Nat.add_le_add_left (touched_le hf s) _)⟩

/-! ### Two cuts give the fixed plan. -/

/-- On the arc from cut (a,b) to cut (p,e), mark penalties inside
and explanations outside. Each cut counts penalties first, explanations second. -/
def marks (a b p e : Nat) : Plan :=
  if a ≤ p ∧ b ≤ e then
    ⟨fun i => decide (a ≤ i ∧ i < p), fun j => decide (j < b ∨ e ≤ j)⟩
  else
    ⟨fun i => decide (a ≤ i ∨ i < p), fun j => decide (e ≤ j ∧ j < b)⟩

def Subplan (s r : Plan) (n : Nat) : Prop :=
  (∀ i, i < n → s.pen i = true → r.pen i = true) ∧
  (∀ j, j < n → s.exp j = true → r.exp j = true)

private theorem cuts_ordered {t : Order n} {a b p e : Nat}
    (ha : Cut t a b) (hp : Cut t p e) : (a ≤ p ∧ b ≤ e) ∨ (p ≤ a ∧ e ≤ b) := by
  obtain ⟨ha, _, la, ra⟩ := ha
  obtain ⟨hp, _, lp, rp⟩ := hp
  by_cases h : a < p
  · exact .inl ⟨by omega, Nat.le_trans (ra a (by omega) (by omega)) (lp a h)⟩
  by_cases g : p < a
  · exact .inr ⟨by omega, Nat.le_trans (rp p (by omega) (by omega)) (la p g)⟩
  omega

private theorem row_marks {t : Order n} {a b p e : Nat}
    (ha : Cut t a b) (hp : Cut t p e) (i j : Nat) :
    bit ((marks a b p e).pen i) + bit ((marks a b p e).exp j) +
      bit (i < a) + bit (j < e) = 1 + bit (i < p) + bit (j < b) := by
  have h := cuts_ordered ha hp
  unfold marks
  split
  · simp only [bit, decide_eq_true_eq]
    repeat' first | split | omega
  · simp only [bit, decide_eq_true_eq]
    repeat' first | split | omega

theorem cost_marks {t : Order n} {a b p e : Nat}
    (ha : Cut t a b) (hp : Cut t p e) :
    cost n (marks a b p e) + a + e = n + p + b := by
  have h := congr_total (n := n) (fun i _ => row_marks ha hp i i)
  simp only [plus, initial, ones, Nat.min_eq_right ha.1, Nat.min_eq_right ha.2.1,
    Nat.min_eq_right hp.1, Nat.min_eq_right hp.2.1] at h
  exact h

private theorem bit_le {p q : Prop} [Decidable p] [Decidable q] (h : p → q) :
    bit p ≤ bit q := by
  unfold bit
  split
  · rename_i hp; simp [h hp]
  · omega

/-- For every subset of the marks, the width of every answer class
is at most the number of marks left uninspected. -/
theorem fixed_upper {t : Order n} {a b p e : Nat} (ha : Cut t a b) (hp : Cut t p e)
    {s : Plan} (hs : Subplan s (marks a b p e) n)
    {f g : Nat → Nat} (hf : Matching n f) (hg : Matching n g)
    (hag : Agrees n s f g) :
    score t f + cost n s ≤ score t g + cost n (marks a b p e) := by
  have h : total n (fun i => bit (t.r i ≤ f i) + bit (s.pen i) + bit (s.exp (f i)) +
        bit (i < a) + bit (f i < e)) ≤
      total n (fun i => bit (t.r i ≤ g i) + 1 + bit (i < p) + bit (g i < b)) := by
    apply mono_sum
    intro i hi
    by_cases hx : touched s f i = true
    · rw [hag i hi hx]
      have m := row_marks ha hp i (f i)
      have u := bit_le (hs.1 i hi)
      have v := bit_le (hs.2 _ (hf.1 i hi))
      omega
    · have h₁ := (local_bounds ha hi (g i)).1
      have h₂ := (local_bounds hp hi (f i)).2
      have hp₀ : bit (s.pen i) = 0 := by
        unfold touched at hx
        cases h : s.pen i <;> simp_all only [bit, Bool.false_eq_true, Bool.true_or, not_true, ite_false]
      have he₀ : bit (s.exp (f i)) = 0 := by
        unfold touched at hx
        cases h : s.exp (f i) <;> simp_all only [bit, Bool.false_eq_true, Bool.or_true, not_true, ite_false]
      omega
  have ef := sum_matching hf (fun j => bit (s.exp j))
  have cf := ((matching_iff n f).mp hf).2 e hp.2.1
  have cg := ((matching_iff n g).mp hg).2 b ha.2.1
  unfold below at cf cg
  simp only [plus, ones, initial, ef, cf, cg] at h
  have hc := cost_marks ha hp
  have := ha.1
  have := hp.1
  unfold score
  unfold cost at *
  omega

private theorem largest (R : Nat → Prop) (hz : R 0) (m : Nat) :
    ∃ k, k ≤ m ∧ R k ∧ ∀ i, i ≤ m → R i → i ≤ k := by
  induction m with
  | zero => exact ⟨0, by omega, hz, by intros; omega⟩
  | succ m ih =>
    by_cases h : R (m+1)
    · exact ⟨m+1, by omega, h, fun _ hi _ => hi⟩
    obtain ⟨k, hk, hr, hu⟩ := ih
    refine ⟨k, by omega, hr, ?_⟩
    intro i hi he
    have hne : i ≠ m+1 := fun hx => h (hx ▸ he)
    exact hu i (by omega) he

structure Peaks (t : Order n) where
  a : Nat
  b : Nat
  p : Nat
  e : Nat
  top : Cut t a b
  bot : Cut t p e
  high : ∀ i j, Cut t i j → i + b ≤ j + a
  low : ∀ i j, Cut t i j → j + p ≤ i + e

/-- Both extreme cuts are attained, including on the empty log. -/
theorem peak_exists (t : Order n) : Nonempty (Peaks t) := by
  have empty : Cut t 0 0 := ⟨by omega, by omega, by intros; omega, by intros; omega⟩
  obtain ⟨l, _, ⟨a, b, top, hab⟩, hl⟩ :=
    largest (fun k => ∃ i j, Cut t i j ∧ i = j + k) ⟨0, 0, empty, rfl⟩ n
  obtain ⟨r, _, ⟨p, e, bot, hpe⟩, hr⟩ :=
    largest (fun k => ∃ i j, Cut t i j ∧ j = i + k) ⟨0, 0, empty, rfl⟩ n
  refine ⟨⟨a, b, p, e, top, bot, ?_, ?_⟩⟩
  · intro i j h
    have := h.1
    by_cases he : i < j
    · omega
    have := hl (i-j) (by omega) ⟨i, j, h, by omega⟩
    omega
  · intro i j h
    have := h.2.1
    by_cases he : j < i
    · omega
    have := hr (j-i) (by omega) ⟨i, j, h, by omega⟩
    omega

variable {t : Order n}

def least (v : Peaks t) := v.a - v.b
def most (v : Peaks t) := n + v.p - v.e
def plan (v : Peaks t) := marks v.a v.b v.p v.e

theorem interval_iff (v : Peaks t) (k : Nat) :
    Possible t k ↔ least v ≤ k ∧ k ≤ most v := by
  rw [possible_iff]
  unfold least most
  have := v.bot.2.1
  constructor
  · intro h
    have h₁ := h _ _ v.top
    have h₂ := h _ _ v.bot
    omega
  · intro h i j hc
    have h₁ := v.high i j hc
    have h₂ := v.low i j hc
    omega

theorem width_eq (v : Peaks t) : least v + cost n (plan v) = most v := by
  have empty : Cut t 0 0 := ⟨by omega, by omega, by intros; omega, by intros; omega⟩
  have := v.high _ _ empty
  have hc := cost_marks v.top v.bot
  unfold least most plan
  omega

private theorem trim (s : Nat → Bool) (m q : Nat)
    (hq : q ≤ total m (fun i => bit (s i))) :
    ∃ r : Nat → Bool, (∀ i, i < m → r i = true → s i = true) ∧
        total m (fun i => bit (r i)) = q := by
  induction m with
  | zero => exact ⟨s, by intros; assumption, by simp only [total] at *; omega⟩
  | succ m ih =>
    rw [total] at hq
    by_cases h : q ≤ total m (fun i => bit (s i))
    · obtain ⟨r, hr, hc⟩ := ih h
      refine ⟨fun i => if i < m then r i else false, ?_, ?_⟩
      · intro i hi h'
        change (if i < m then r i else false) = true at h'
        split at h'
        · exact hr i (by omega) h'
        · contradiction
      · have he : total m (fun i => bit ((if i < m then r i else false) = true)) =
            total m (fun i => bit (r i = true)) := by
          apply congr_total
          intro i hi
          simp [hi]
        rw [total, he, hc]
        simp [bit]
    · refine ⟨s, by intros; assumption, ?_⟩
      rw [total]
      have hb : bit (s m) ≤ 1 := by unfold bit; split <;> omega
      omega

theorem subplan_exists (s : Plan) {q : Nat} (hq : q ≤ cost n s) :
    ∃ r, Subplan r s n ∧ cost n r = q := by
  let x := total n fun i => bit (s.pen i)
  unfold cost at hq
  obtain ⟨a, ha, ca⟩ := trim s.pen n (min q x) (by unfold x; omega)
  obtain ⟨b, hb, cb⟩ := trim s.exp n (q - x) (by unfold x; omega)
  refine ⟨⟨a,b⟩, ⟨ha,hb⟩, ?_⟩
  change total n (fun i => bit (a i)) + total n (fun i => bit (b i)) = q
  omega

/-- One answer source works against every schedule simultaneously. In particular,
it works for the schedule produced by any adaptive auditor on this very source. -/
theorem uniform_lower (v : Peaks t) :
    ∃ f, Matching n f ∧ score t f = least v ∧
      ∀ s, ∃ g, Matching n g ∧ Agrees n s f g ∧
        score t f + cost n (plan v) ≤ score t g + cost n s := by
  have hw := width_eq v
  obtain ⟨f, hf, lo⟩ := (interval_iff v (least v)).mpr (by omega)
  obtain ⟨u, hu, hi⟩ := (interval_iff v (most v)).mpr (by omega)
  refine ⟨f, hf, lo, ?_⟩
  intro s
  obtain ⟨g, hg, ha, hb⟩ := force_answers t s hf hu
  exact ⟨g, hg, ha, by omega⟩

theorem agrees_symm {s : Plan} {f g : Nat → Nat}
    (hf : Matching n f) (hg : Matching n g) (ha : Agrees n s f g) : Agrees n s g f := by
  intro i hi ht
  obtain ⟨j, hj, hjg⟩ := find_slot hf (hg.1 i hi)
  by_cases hp : s.pen i = true
  · exact (ha i hi (by simp [touched, hp])).symm
  have he : s.exp (g i) = true := by simpa [touched, hp] using ht
  have hjf := ha j hj (by simp [touched, hjg, he])
  have hji := unique_slot hg hj hi (hjf.trans hjg)
  exact hji ▸ hjg

/-- A fixed inspection budget q can guarantee residual width at most u exactly
when q + u covers the initial width. The lower bound uses uniform_lower. -/
theorem budget_iff (v : Peaks t) (q u : Nat) :
    (∃ s, cost n s ≤ q ∧ ∀ f g, Matching n f → Matching n g → Agrees n s f g →
      score t f ≤ score t g + u) ↔ most v - least v ≤ q + u := by
  have hw := width_eq v
  constructor
  · rintro ⟨s, hq, h⟩
    obtain ⟨f, hf, _, hbad⟩ := uniform_lower v
    obtain ⟨g, hg, ha, hb⟩ := hbad s
    have := h g f hg hf (agrees_symm hf hg ha)
    omega
  · intro h
    obtain ⟨s, hs, hc⟩ := subplan_exists (n := n) (plan v) (q := min q (cost n (plan v))) (by omega)
    refine ⟨s, by omega, ?_⟩
    intro f g hf hg ha
    have hu := fixed_upper v.top v.bot hs hf hg ha
    unfold plan at *
    omega

/-- Keep known links and fix one more mate at each step. -/
private theorem interpolate_aux (t : Order n) (s : Plan) {f : Nat → Nat}
    (hf : Matching n f) {k : Nat} (hlo : score t f ≤ k) (m : Nat) (hm : m ≤ n)
    (g : Nat → Nat) (hg : Matching n g) (ha : Agrees n s f g)
    (hfix : ∀ i, m ≤ i → i < n → g i = f i) (hhi : k ≤ score t g) :
    ∃ u, Matching n u ∧ Agrees n s f u ∧ score t u = k := by
  induction m generalizing g with
  | zero =>
    have heq : score t g = score t f := by
      apply congr_total
      intro i hi
      rw [hfix i (by omega) hi]
    exact ⟨g, hg, ha, by omega⟩
  | succ m ih =>
    by_cases eq : score t g = k
    · exact ⟨g, hg, ha, eq⟩
    obtain ⟨j, hj, he⟩ := find_slot hg (hf.1 m hm)
    let u := fun x => g (exchange m j x)
    have at_m : u m = f m := by simp [u, exchange, he]
    have keep : ∀ i, i < n → g i = f i → u i = f i := by
      intro i hi hi'
      by_cases h : i = m
      · exact h ▸ at_m
      have hn : i ≠ j := by
        intro hij
        exact h (unique_slot hf hi hm (by rw [← hi', hij, he]))
      simp [u, exchange, h, hn, hi']
    apply ih (by omega) u (exchanged hg hm hj)
    · exact fun i hi hit => keep i hi (ha i hi hit)
    · intro i hi hn
      by_cases h : i = m
      · exact h ▸ at_m
      exact keep i hn (hfix i (by omega) hn)
    · have h := swap_loss t g hm hj
      unfold u
      omega

/-- Even after inspecting links there are no gaps in the remaining scores. -/
theorem interpolate (t : Order n) {s : Plan} {f g : Nat → Nat}
    (hf : Matching n f) (hg : Matching n g) (ha : Agrees n s f g)
    {k : Nat} (hlo : score t f ≤ k) (hhi : k ≤ score t g) :
    ∃ u, Matching n u ∧ Agrees n s f u ∧ score t u = k :=
  interpolate_aux t s hf hlo n (by omega) g hg ha (by intros; omega) hhi

/-- A smaller budget leaves two possible answers in one transcript that
differ by exactly one. Even parity is open. -/
theorem parity_lower (v : Peaks t) :
    ∃ f, Matching n f ∧ ∀ s, cost n s < cost n (plan v) →
      ∃ g, Matching n g ∧ Agrees n s f g ∧ score t g = score t f + 1 ∧
        score t g % 2 ≠ score t f % 2 := by
  obtain ⟨f, hf, _, h⟩ := uniform_lower v
  refine ⟨f, hf, ?_⟩
  intro s hs
  obtain ⟨g, hg, ha, hb⟩ := h s
  obtain ⟨u, hu, hu', he⟩ := interpolate t hf hg ha (k := score t f + 1) (by omega) (by omega)
  exact ⟨u, hu, hu', he, by omega⟩

/-- Alternating E P E P ... has i+1 explanations before penalty i. -/
def alternating (n : Nat) : Order n :=
  ⟨fun i => i + 1, fun _ h => h, fun _ _ h _ => Nat.succ_le_succ h⟩

def alternatingPeaks (m : Nat) : Peaks (alternating (m+1)) where
  a := 0
  b := 0
  p := 0
  e := 1
  top := ⟨by omega, by omega, by intros; omega, by intros; omega⟩
  bot := ⟨by omega, by omega, by intros; omega, fun i _ _ => Nat.succ_pos i⟩
  high := by
    intro i j h
    cases i with
    | zero => omega
    | succ i =>
      have h' : i + 1 ≤ j := h.2.2.1 i (by omega)
      omega
  low := by
    intro i j h
    by_cases hi : i < m+1
    · have h' : j ≤ i + 1 := h.2.2.2 i (by omega) hi
      omega
    · have := h.2.1
      omega

theorem alternating_iff (m k : Nat) : Possible (alternating (m+1)) k ↔ k ≤ m := by
  rw [interval_iff (alternatingPeaks m)]
  simp [least, most, alternatingPeaks]

theorem ten_pairs : (∀ k, Possible (alternating 10) k ↔ k ≤ 9) ∧
    cost 10 (plan (alternatingPeaks 9)) = 9 :=
  ⟨alternating_iff 9, by decide⟩

end EveryTimestamp
