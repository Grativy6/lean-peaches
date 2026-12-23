import Std

/-!
# Can You Break It?
### the metal speaks for itself.

Christopher D. Pang with Hearthline · Lean PEACHES

A workshop in elementary proofs. Start with a tray of integers at least two.
A split must name the piece, show its two children and keep the rest.
The empty tray is allowed only as the product convention for one.
Every theorem here is a statement about arithmetic or a specified record.

Guide
* Rank · A countdown equivalent to a fixed bound on every walk.
* Prime · Euclid's lemma and uniqueness for given prime trays.
* Witness · What justifies ruling out every split.
* Shop · Finite descent, existence and exact route length.
* Ceiling · Exactly two tight starts in each power-of-two band.
* Report · Yes, no, idk and the extra fact of having tried.
* Attack · Seven displays of 24 and a counterfeit move.
* Growth · Termination under a weaker rule and a check of the untouched pieces.
-/

/-- Multiplication of a finite tray of natural numbers. -/
noncomputable def List.prod : List Nat → Nat
  | [] => 1
  | x :: xs => x * List.prod xs

namespace BreakIt

/-- A prime in the elementary, multiplicative sense. -/
def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ a b : Nat, p = a * b → a = 1 ∨ b = 1

/-- A tray holds factors of at least two. The empty tray represents one. -/
def Sound (xs : List Nat) : Prop := ∀ a ∈ xs, 2 ≤ a

/-- Every entry comes with its own irreducibility claim. -/
def Finished (xs : List Nat) : Prop := ∀ p ∈ xs, Prime p

end BreakIt

namespace BreakIt.Rank

/-!
## How many more moves?

A move may be any declared relation on states. A walk may revisit a state
and may stop early. A budget limits every possible walk. The smallest
valid countdown at a state is exactly the length of a longest walk from it.
-/

variable {S : Type u} {step : S → S → Prop} {s t start : S} {n B : Nat} {r : S → Nat}

noncomputable def Walk (step : S → S → Prop) (s : S) : Nat → Prop
  | 0 => True
  | n + 1 => ∃ t, step s t ∧ Walk step t n

def Falls (step : S → S → Prop) (r : S → Nat) : Prop :=
  ∀ s t, step s t → r t < r s

theorem length_le (h : Falls step r) (w : Walk step s n) : n ≤ r s := by
  induction n generalizing s with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨t,move,tail⟩ := w
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih tail) (h s t move))

/-- Select the largest achievable length up to the stated ceiling.
    Existence of walks can be undecidable for arbitrary relations. -/
noncomputable def longest (step : S → S → Prop) (B : Nat) (s : S) : Nat := by
  classical
  exact Nat.rec 0 (fun i old => if Walk step s (i + 1) then i + 1 else old) B

theorem longest_spec (bound : ∀ n, Walk step s n → n ≤ B) :
    Walk step s (longest step B s) ∧ ∀ n, Walk step s n → n ≤ longest step B s := by
  induction B with
  | zero => exact ⟨True.intro, bound⟩
  | succ b ih =>
    by_cases hit : Walk step s (b + 1)
    · have eq : longest step (b+1) s = b+1 := by simp [longest,hit]
      rw [eq]
      exact ⟨hit,bound⟩
    · have eq : longest step (b+1) s = longest step b s := by simp [longest,hit]
      rw [eq]
      apply ih
      intro n w
      have ne : n ≠ b+1 := fun e => hit (e ▸ w)
      have := bound n w
      omega

theorem longest_falls (bound : ∀ s n, Walk step s n → n ≤ B) :
    Falls step (longest step B) := by
  intro s t move
  exact (longest_spec (bound s)).2 (longest step B t + 1)
    ⟨t,move,(longest_spec (bound t)).1⟩

theorem longest_le (bound : ∀ n, Walk step s n → n ≤ B) (h : Falls step r) :
    longest step B s ≤ r s :=
  length_le h (longest_spec bound).1

theorem budget_iff (step : S → S → Prop) (B : Nat) :
    (∀ s n, Walk step s n → n ≤ B) ↔ ∃ r : S → Nat, Falls step r ∧ ∀ s, r s ≤ B := by
  constructor
  · intro bound
    exact ⟨longest step B, longest_falls bound,
      fun s => bound s _ (longest_spec (bound s)).1⟩
  · rintro ⟨f,falls,cap⟩ s n w
    exact Nat.le_trans (length_le falls w) (cap s)

/-- A fixed starting state needs a countdown only where the rules can take it. -/
inductive Reaches (step : S → S → Prop) (start : S) : S → Prop where
  | here : Reaches step start start
  | more {s t} : Reaches step start s → step s t → Reaches step start t

def FallsFrom (step : S → S → Prop) (start : S) (r : S → Nat) : Prop :=
  ∀ s t, Reaches step start s → step s t → r t < r s

theorem length_le_from (h : FallsFrom step start r)
    (reach : Reaches step start s) (w : Walk step s n) : n ≤ r s := by
  induction n generalizing s with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨t,move,tail⟩ := w
    exact Nat.succ_le_of_lt
      (Nat.lt_of_le_of_lt (ih (reach.more move) tail) (h s t reach move))

theorem reached_bound (bound : ∀ n, Walk step start n → n ≤ B)
    (reach : Reaches step start s) : ∀ n, Walk step s n → n ≤ B := by
  induction reach with
  | here => exact bound
  | more prior move ih =>
    intro n w
    exact Nat.le_trans (Nat.le_succ _) (ih (n+1) ⟨_,move,w⟩)

theorem longest_falls_from (bound : ∀ n, Walk step start n → n ≤ B) :
    FallsFrom step start (longest step B) := by
  intro s t reach move
  exact (longest_spec (reached_bound bound reach)).2 (longest step B t + 1)
    ⟨t,move,(longest_spec (reached_bound bound (reach.more move))).1⟩

theorem longest_le_from (bound : ∀ n, Walk step start n → n ≤ B)
    (h : FallsFrom step start r) (reach : Reaches step start s) :
    longest step B s ≤ r s :=
  length_le_from h reach (longest_spec (reached_bound bound reach)).1

theorem local_budget_iff (step : S → S → Prop) (start : S) (B : Nat) :
    (∀ n, Walk step start n → n ≤ B) ↔
      ∃ r : S → Nat, FallsFrom step start r ∧ r start ≤ B := by
  constructor
  · intro bound
    exact ⟨longest step B, longest_falls_from bound, bound _ (longest_spec bound).1⟩
  · rintro ⟨f,falls,cap⟩ n w
    exact Nat.le_trans (length_le_from falls .here w) cap

end BreakIt.Rank

namespace BreakIt

/-! ### Why two finished trays agree

Every successful split raises the entry count. Uniqueness needs a
different argument. Follow one prime from the first tray across the
second, cancel it once, then repeat on the remaining entries. -/

/-- A nonunit divisor of a prime is the whole prime. -/
theorem Prime.only_divisors {p d : Nat} (hp : Prime p) (hd : d ∣ p) :
    d = 1 ∨ d = p := by
  obtain ⟨k, eq⟩ := hd
  rcases hp.2 d k eq with unit | unit
  · exact .inl unit
  · exact .inr (by simpa [unit] using eq.symm)

/-- Euclid's lemma. When p does not divide a, their gcd is one.
    Then gcd(p b, a b) equals b, so p divides b. -/
theorem Prime.euclid {p a b : Nat} (hp : Prime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  rcases hp.only_divisors (Nat.gcd_dvd_left p a) with unit | whole
  · have h' := Nat.dvd_gcd (Nat.dvd_mul_right p b) h
    exact .inr (by simpa [Nat.gcd_mul_right, unit] using h')
  · exact .inl (Nat.gcd_eq_left_iff_dvd.mp whole)

/-- A prime dividing a product of primes appears on the tray. -/
theorem Prime.on_tray {p : Nat} {xs : List Nat} (hp : Prime p)
    (done : Finished xs) (divides : p ∣ xs.prod) : p ∈ xs := by
  have big := hp.1
  induction xs with
  | nil =>
    have : p = 1 := Nat.eq_one_of_dvd_one divides
    omega
  | cons a rest ih =>
    rcases hp.euclid (a := a) (b := rest.prod) divides with left | right
    · have ha := done a (by simp)
      rcases ha.only_divisors left with unit | same
      · omega
      · exact List.mem_cons.mpr (.inl same)
    · exact List.mem_cons.mpr (.inr (ih (fun q hq => done q (by simp [hq])) right))

/-- Reordering entries preserves their product, including repeated entries. -/
theorem perm_product {xs ys : List Nat} (order : xs.Perm ys) : xs.prod = ys.prod := by
  induction order with
  | nil => rfl
  | cons a _ ih => simp only [List.prod, ih]
  | swap a b tail => simp only [List.prod, ← Nat.mul_assoc, Nat.mul_comm a b]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Uniqueness up to order. Erasing just one occurrence keeps multiplicities. -/
theorem unique {xs ys : List Nat} (hx : Finished xs) (hy : Finished ys)
    (eq : xs.prod = ys.prod) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons q tail =>
      have big := (hy q (by simp)).1
      have unit : q ∣ (1 : Nat) := by
        change q ∣ List.prod []
        rw [eq]
        exact Nat.dvd_mul_right q tail.prod
      have := Nat.eq_one_of_dvd_one unit
      omega
  | cons p rest ih =>
    have hp := hx p (by simp)
    have divides : p ∣ ys.prod := by rw [← eq]; exact Nat.dvd_mul_right p rest.prod
    have order := List.perm_cons_erase (hp.on_tray hy divides)
    have pos : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1
    have smaller : rest.prod = (ys.erase p).prod :=
      Nat.eq_of_mul_eq_mul_left pos (eq.trans (perm_product order))
    have aligned := ih (fun q hq => hx q (by simp [hq]))
      (fun q hq => hy q (List.mem_of_mem_erase hq)) smaller
    exact (aligned.cons p).trans order.symm

/-- The same product and the same prime entries with multiplicity are
    equivalent tests once both trays are finished. -/
theorem finished_product_iff_perm {xs ys : List Nat} (hx : Finished xs) (hy : Finished ys) :
    xs.prod = ys.prod ↔ xs.Perm ys :=
  ⟨unique hx hy, perm_product⟩

theorem same_multiplicity {xs ys : List Nat} (hx : Finished xs) (hy : Finished ys)
    (eq : xs.prod = ys.prod) (p : Nat) : xs.count p = ys.count p :=
  (unique hx hy eq).count_eq p

end BreakIt

namespace BreakIt.Witness

private theorem lt_square {d : Nat} (hd : 2 ≤ d) : d < d * d := by
  have h := Nat.mul_lt_mul_of_pos_left (show 1 < d by omega) (show d > 0 by omega)
  simpa using h

/-- A proper split has a smaller (or tied) side whose square fits.
    The bound includes equality, so it also covers a split into twins. -/
theorem all_tests_iff (n : Nat) :
    Prime n ↔ 2 ≤ n ∧ ∀ d : Nat, 2 ≤ d → d * d ≤ n → ¬ d ∣ n := by
  constructor
  · rintro ⟨hn, prime⟩
    refine ⟨hn, ?_⟩
    rintro d hd small ⟨q, eq⟩
    have lt := Nat.lt_of_lt_of_le (lt_square hd) small
    rcases prime d q eq with one | one
    · omega
    · rw [one, Nat.mul_one] at eq
      omega
  · rintro ⟨hn, clear⟩
    refine ⟨hn, ?_⟩
    intro a b eq
    by_cases ha : a = 1
    · exact Or.inl ha
    by_cases hb : b = 1
    · exact Or.inr hb
    have a0 : a ≠ 0 := by intro h; simp [h] at eq; omega
    have b0 : b ≠ 0 := by intro h; simp [h] at eq; omega
    rcases Nat.le_total a b with le | le
    · exact (clear a (by omega) (by rw [eq]; exact Nat.mul_le_mul_left a le) ⟨b, eq⟩).elim
    · exact (clear b (by omega) (by rw [eq, Nat.mul_comm a b]; exact Nat.mul_le_mul_left b le)
        ⟨a, eq.trans (Nat.mul_comm a b)⟩).elim

/-- Checking just the primes in the same range is enough. Strong induction
    rules out each candidate. If it were a divisor, all of its smaller
    candidate divisors would already have been ruled out, making it prime. -/
theorem prime_tests_iff (n : Nat) :
    Prime n ↔ 2 ≤ n ∧ ∀ p : Nat, Prime p → p * p ≤ n → ¬ p ∣ n := by
  rw [all_tests_iff n]
  constructor
  · exact fun ⟨hn, clear⟩ => ⟨hn, fun p hp => clear p hp.1⟩
  · rintro ⟨hn, clear⟩
    refine ⟨hn, ?_⟩
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro hd small divides
      refine clear d ((all_tests_iff d).mpr ⟨hd, ?_⟩) small divides
      intro r hr rsq factor
      have lt := Nat.lt_of_lt_of_le (lt_square hr) rsq
      have le := Nat.le_of_dvd (show 0 < n by omega) divides
      exact ih r lt hr (Nat.le_trans rsq le) (Nat.dvd_trans factor divides)

/-- Beyond an inspected range, every candidate's square is too large. -/
private theorem below {n d k : Nat} (small : d * d ≤ n) (limit : n < k * k) : d < k := by
  apply Nat.lt_of_not_ge
  intro le
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul le le) small) limit

/-- For seven, the one required check is two. -/
theorem seven : Prime 7 := by
  refine (all_tests_iff 7).mpr ⟨by decide, ?_⟩
  intro d hd small
  have lt := below small (show 7 < 3 * 3 by decide)
  have eq : d = 2 := by omega
  rw [eq]
  decide

/-- The failure of strict inequality. Every test with d² < 49 passes,
    but d = 7 witnesses a split. -/
theorem square_trap :
    (∀ d : Nat, 2 ≤ d → d * d < 49 → ¬ d ∣ 49) ∧ 7 ∣ 49 ∧ ¬ Prime 49 := by
  refine ⟨?_, by decide, fun h => ((all_tests_iff 49).mp h).2 7 (by decide) (by decide) (by decide)⟩
  intro d hd small
  have lt : d < 7 := below (n := 48) (by omega) (by decide)
  have checks : ∀ i : Fin 7, 2 ≤ i.val → ¬ i.val ∣ 49 := by decide
  exact checks ⟨d, lt⟩ hd

/-- A complete elementary certificate for 97 stops at nine. -/
theorem ninety_seven : Prime 97 := by
  refine (all_tests_iff 97).mpr ⟨by decide, ?_⟩
  intro d hd small
  have lt := below small (show 97 < 10 * 10 by decide)
  have checks : ∀ i : Fin 10, 2 ≤ i.val → ¬ i.val ∣ 97 := by decide
  exact checks ⟨d, lt⟩ hd

end BreakIt.Witness

namespace BreakIt.Shop

/-! A step replaces precisely one piece by two nonunits. The witness
    includes the rest of the tray, so reordering costs no extra steps. -/
def Split (xs ys : List Nat) : Prop :=
  ∃ a b : Nat, ∃ rest : List Nat, 2 ≤ a ∧ 2 ≤ b ∧
    xs.Perm (a*b :: rest) ∧ ys.Perm (a :: b :: rest)

variable {xs ys zs : List Nat} {t n : Nat}

theorem singleton (h : 2 ≤ n) : Sound [n] := by
  simpa [Sound] using h

theorem sound_of_finished (h : Finished xs) : Sound xs :=
  fun p hp => (h p hp).1

theorem product_bound (h : Sound xs) : 2^xs.length ≤ xs.prod := by
  induction xs with
  | nil => exact Nat.le_refl 1
  | cons a rest ih =>
    have tail := ih (fun x hx => h x (by simp [hx]))
    simp only [List.length_cons, Nat.pow_succ, List.prod]
    rw [Nat.mul_comm _ 2]
    exact Nat.mul_le_mul (h a (by simp)) tail

theorem capacity (h : Sound xs) : xs.length ≤ xs.prod.log2 := by
  have pos : 0 < 2^xs.length := Nat.pow_pos (by decide)
  have bound := product_bound h
  exact (Nat.le_log2 (by omega : xs.prod ≠ 0)).mpr bound

theorem step_law (s : Split xs ys) :
    ys.prod = xs.prod ∧ ys.length = xs.length + 1 ∧ (Sound xs → Sound ys) := by
  obtain ⟨a,b,rest,ha,hb,x,y⟩ := s
  refine ⟨?_,?_,?_⟩
  · rw [perm_product y,perm_product x]
    simp only [List.prod, Nat.mul_assoc]
  · rw [x.length_eq,y.length_eq]
    rfl
  · intro old p hp
    rcases List.mem_cons.mp (y.mem_iff.mp hp) with rfl | here
    · exact ha
    rcases List.mem_cons.mp here with rfl | there
    · exact hb
    exact old p (x.mem_iff.mpr (List.mem_cons_of_mem _ there))

theorem at_rest (h : Sound xs) : Finished xs ↔ ¬ ∃ ys, Split xs ys := by
  constructor
  · rintro done ⟨_,a,b,_,ha,hb,x,_⟩
    have prime := done (a*b) (x.mem_iff.mpr (by simp))
    rcases prime.2 a b rfl with e | e <;> omega
  · intro stop p mem
    have big := h p mem
    refine ⟨big, ?_⟩
    intro a b eq
    by_cases unit : a = 1 ∨ b = 1
    · exact unit
    have a0 : a ≠ 0 := by intro e; simp [e] at eq; omega
    have b0 : b ≠ 0 := by intro e; simp [e] at eq; omega
    exact False.elim (stop ⟨a :: b :: xs.erase p,a,b,xs.erase p,by omega,by omega,
      by rw [← eq]; exact List.perm_cons_erase mem, .refl _⟩)

/-- Each finite record follows the one-piece rule, including its intermediate trays. -/
inductive Run : List Nat → Nat → List Nat → Prop where
  | stop (s : List Nat) : Run s 0 s
  | next {s u v : List Nat} {k : Nat} : Split s u → Run u k v → Run s (k+1) v

theorem account (run : Run xs t ys) (h : Sound xs) :
    Sound ys ∧ ys.prod = xs.prod ∧ ys.length = xs.length + t := by
  induction run with
  | stop => exact ⟨h,rfl,rfl⟩
  | next step _ ih =>
    obtain ⟨eq,len,carry⟩ := step_law step
    obtain ⟨ok,e,l⟩ := ih (carry h)
    exact ⟨ok,e.trans eq,by omega⟩

theorem run_budget (run : Run xs t ys) (h : Sound xs) :
    2^(xs.length+t) ≤ xs.prod ∧ xs.length + t ≤ xs.prod.log2 := by
  obtain ⟨ok,e,l⟩ := account run h
  rw [← l,← e]
  exact ⟨product_bound ok,capacity ok⟩

theorem from_one (h : 2 ≤ n) (run : Run [n] t ys) :
    2^(t+1) ≤ n ∧ t ≤ n.log2 - 1 := by
  have b := run_budget run (singleton h)
  simp only [List.prod, Nat.mul_one, List.length_cons, List.length_nil, Nat.zero_add] at b
  exact ⟨by rw [Nat.add_comm]; exact b.1,by omega⟩

noncomputable def room (xs : List Nat) := xs.prod.log2 - xs.length

theorem countdown (h : Sound xs) (move : Split xs ys) : room ys + 1 = room xs := by
  have step := step_law move
  have fits := capacity (step.2.2 h)
  unfold room
  rw [step.1,step.2.1] at fits ⊢
  omega

/-- Existence follows from the remaining budget. One can take any available split. -/
theorem finish (h : Sound xs) : ∃ t ys, Run xs t ys ∧ Finished ys := by
  suffices ∀ k : Nat, ∀ s : List Nat, Sound s → room s ≤ k →
      ∃ t ys, Run s t ys ∧ Finished ys from this (room xs) xs h (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro s hs cap
    refine ⟨0,s,.stop _,(at_rest hs).mpr ?_⟩
    rintro ⟨u,move⟩
    have := countdown hs move
    omega
  | succ k ih =>
    intro s hs cap
    by_cases more : ∃ u, Split s u
    · obtain ⟨u,move⟩ := more
      have := countdown hs move
      obtain ⟨t,z,run,done⟩ := ih u ((step_law move).2.2 hs) (by omega)
      exact ⟨t+1,z,.next move run,done⟩
    · exact ⟨0,s,.stop _,(at_rest hs).mpr more⟩

/-- Elementary prime decomposition, including the empty product for one. -/
theorem existence (h : 0 < n) : ∃ ps : List Nat, Finished ps ∧ ps.prod = n := by
  by_cases one : n = 1
  · exact ⟨[],by simp [Finished],one.symm⟩
  have ok := singleton (show 2 ≤ n by omega)
  obtain ⟨_,ps,run,done⟩ := finish ok
  exact ⟨ps,done,by simpa [List.prod] using (account run ok).2.1⟩

/-- A completed record is exact. Every other completion takes the same
    number of splits and leaves the same primes, including duplicates. -/
theorem same_finish {u : Nat} (h : Sound xs) (a : Run xs t ys) (b : Run xs u zs)
    (ay : Finished ys) (bz : Finished zs) : ys.Perm zs ∧ t = u := by
  obtain ⟨_,e,l⟩ := account a h
  obtain ⟨_,f,j⟩ := account b h
  have order := unique ay bz (e.trans f.symm)
  have := order.length_eq
  exact ⟨order,by omega⟩

/-- A supplied prime tray is a certificate for the exact remaining budget.
    It need not be in the order produced by any particular run. -/
theorem exact_budget {ps : List Nat} (h : Sound xs) (done : Finished ps)
    (same : ps.prod = xs.prod) :
    Rank.Walk Split xs t ↔ xs.length + t ≤ ps.length := by
  induction t generalizing xs with
  | zero =>
    obtain ⟨_,ys,run,fin⟩ := finish h
    obtain ⟨_,eq,len⟩ := account run h
    have := (unique fin done (eq.trans same.symm)).length_eq
    exact ⟨fun _ => by omega,fun _ => trivial⟩
  | succ t ih =>
    constructor
    · rintro ⟨ys,move,tail⟩
      obtain ⟨eq,sz,ok⟩ := step_law move
      have := (ih (ok h) (same.trans eq.symm)).mp tail
      omega
    · intro fits
      have unfinished : ¬ Finished xs := by
        intro fin
        have := (unique done fin same).length_eq
        omega
      obtain ⟨ys,move⟩ := Classical.byContradiction
        (fun no => unfinished ((at_rest h).mpr no))
      obtain ⟨eq,sz,ok⟩ := step_law move
      exact ⟨ys,move,(ih (ok h) (same.trans eq.symm)).mpr (by omega)⟩

end BreakIt.Shop

namespace BreakIt.Ceiling
open Shop

/-- In a tray of k pieces, either every piece is a two, or a single three
    is allowed among the twos, or the product has reached the next band.
    The arithmetic statement avoids fractions by multiplying through by two. -/
theorem gap {xs : List Nat} (ok : Sound xs) :
    xs.prod = 2^xs.length ∨
    2 * xs.prod = 3 * 2^xs.length ∨
    2 * 2^xs.length ≤ xs.prod := by
  induction xs with
  | nil => exact .inl rfl
  | cons a rest ih =>
    have big := ok a (by simp)
    have tail : Sound rest := fun x hx => ok x (by simp [hx])
    have lower := product_bound tail
    simp only [List.length_cons, Nat.pow_succ, List.prod]
    by_cases two : a = 2
    · subst a
      rcases ih tail with eq|eq|le <;> omega
    by_cases three : a = 3
    · subst a
      rcases ih tail with eq|eq|le <;> omega
    have high := Nat.mul_le_mul_right rest.prod (show 4 ≤ a by omega)
    omega

theorem repeated (a k : Nat) : (List.replicate k a).prod = a^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.prod,ih,Nat.pow_succ,Nat.mul_comm]

theorem two : Prime 2 := by
  refine (Witness.all_tests_iff 2).mpr ⟨by decide,?_⟩
  intro d hd small
  have := Nat.mul_le_mul hd hd
  omega

theorem three : Prime 3 := by
  refine (Witness.all_tests_iff 3).mpr ⟨by decide,?_⟩
  intro d hd small
  have := Nat.mul_le_mul hd hd
  omega

theorem repeat_finished {p : Nat} (hp : Prime p) (k : Nat) :
    Finished (List.replicate k p) := by
  intro q hq
  exact (List.mem_replicate.mp hq).2.symm ▸ hp

/-- A run using all k allowed splits in [2^(k+1), 2^(k+2)) exists
    at exactly two starting numbers in this band. -/
theorem two_starts {k n : Nat} (band : 2^(k+1) ≤ n ∧ n < 2^(k+2)) :
    Rank.Walk Split [n] k ↔ n = 2^(k+1) ∨ n = 3 * 2^k := by
  have h : 2 ≤ n := Nat.le_trans (show 2^1 ≤ 2^(k+1) from
    Nat.pow_le_pow_right (by decide) (by omega)) band.1
  have ok := singleton h
  constructor
  · intro path
    obtain ⟨ps,done,prod⟩ := existence (show 0 < n by omega)
    have same : ps.prod = List.prod [n] := by simpa [List.prod]
    have fits := (exact_budget ok done same).mp path
    have bound := capacity (sound_of_finished done)
    have high := (Nat.log2_lt (by omega : n ≠ 0)).mpr band.2
    have len : ps.length = k+1 := by
      rw [prod] at bound
      simp at fits
      omega
    have narrow := gap (sound_of_finished done)
    rw [prod,len] at narrow
    have upper := band.2
    rw [Nat.pow_succ 2 (k+1),Nat.pow_succ 2 k] at upper
    rw [Nat.pow_succ 2 k] at narrow ⊢
    omega
  · rintro (rfl|rfl)
    · have prod : (List.replicate (k+1) 2).prod = List.prod [2^(k+1)] := by
        simp [List.prod,repeated]
      exact (exact_budget ok (repeat_finished two _) prod).mpr (by simp [Nat.add_comm])
    · have done : Finished (3 :: List.replicate k 2) := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl|tail
        · exact three
        · exact repeat_finished two k x tail
      have prod : (3 :: List.replicate k 2).prod = List.prod [3*2^k] := by
        simp [List.prod,repeated]
      exact (exact_budget ok done prod).mpr (by simp [Nat.add_comm])

/-- The unused portion of the logarithmic budget can be arbitrarily large.
    For 9^m the prime tray has 2m threes while 8^m already fits. -/
theorem slack (m : Nat) :
    Finished (List.replicate (2*m) 3) ∧
    (List.replicate (2*m) 3).prod = 9^m ∧
    (List.replicate (2*m) 3).length + m ≤ (9^m : Nat).log2 := by
  refine ⟨repeat_finished three _,?_,?_⟩
  · rw [repeated,Nat.pow_mul]
  · apply (Nat.le_log2 (Nat.ne_of_gt (Nat.pow_pos (by decide)))).mpr
    rw [List.length_replicate,show 2*m + m = 3*m by omega,Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _

theorem forty_two :
    Rank.Walk Split [42] 2 ∧ ¬ Rank.Walk Split [42] 3 ∧ Nat.log2 42 = 5 := by
  have done : Finished [2,3,7] := by
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl
    · exact two
    · exact three
    · exact Witness.seven
  have eq : List.prod [2,3,7] = List.prod [42] := rfl
  have ok := singleton (by decide : 2 ≤ 42)
  exact ⟨(exact_budget ok done eq).mpr (by decide),
    fun w => (by decide : ¬ [42].length + 3 ≤ [2,3,7].length) ((exact_budget ok done eq).mp w),
    by decide⟩

end BreakIt.Ceiling

namespace BreakIt.Report
open Witness Ceiling

/-! ## Can you break it?

The input n is at least two. Each mark records an actual division test.
The remainders are fixed by n. The question "did that attempt work?"
is local. The report "can the number split?" refers to the whole checklist.
IDK describes the supplied record only. -/

inductive Answer where
  | yes | no | idk
  deriving DecidableEq

open Answer
abbrev Marks := Nat → Prop

def Due (n p : Nat) := Prime p ∧ p*p ≤ n
def Attempted (n : Nat) (t : Marks) := ∃ p, Due n p ∧ t p
def Hit (n : Nat) (t : Marks) := ∃ p, Due n p ∧ t p ∧ p ∣ n
def Complete (n : Nat) (t : Marks) := ∀ p, Due n p → t p

noncomputable def answer (n : Nat) (t : Marks) : Answer := by
  classical
  exact if Hit n t then yes else if Complete n t then no else idk

variable {n : Nat} {t u : Marks}

theorem yes_iff : answer n t = yes ↔ Hit n t := by
  classical
  unfold answer
  split <;> simp_all
  split <;> simp

theorem no_iff : answer n t = no ↔ ¬ Hit n t ∧ Complete n t := by
  classical
  unfold answer
  split <;> simp_all

theorem idk_iff : answer n t = idk ↔
    (∀ p, Due n p → t p → ¬ p ∣ n) ∧ ∃ p, Due n p ∧ ¬ t p := by
  classical
  have missing : ¬ Complete n t ↔ ∃ p, Due n p ∧ ¬ t p := by simp [Complete]
  have misses : ¬ Hit n t ↔ ∀ p, Due n p → t p → ¬ p ∣ n := by simp [Hit]
  rw [← missing,← misses]
  unfold answer
  split <;> simp_all

theorem yes_has_witness (h : answer n t = yes) :
    ∃ p q : Nat, t p ∧ Prime p ∧ 2 ≤ q ∧ n = p*q := by
  obtain ⟨p,⟨prime,small⟩,mark,q,eq⟩ := yes_iff.mp h
  rw [eq] at small
  have := prime.1
  exact ⟨p,q,mark,prime,Nat.le_trans prime.1 (Nat.le_of_mul_le_mul_left small (by omega)),eq⟩

theorem no_exactly (big : 2 ≤ n) :
    answer n t = no ↔ Prime n ∧ Complete n t := by
  rw [no_iff]
  constructor
  · rintro ⟨miss,all⟩
    exact ⟨(prime_tests_iff n).mpr ⟨big, fun p hp sq d =>
      miss ⟨p,⟨hp,sq⟩,all p ⟨hp,sq⟩,d⟩⟩,all⟩
  · rintro ⟨prime,all⟩
    exact ⟨fun ⟨p,⟨hp,sq⟩,_,d⟩ => (prime_tests_iff n).mp prime |>.2 p hp sq d,all⟩

theorem settled_stays (big : 2 ≤ n) (add : ∀ p, t p → u p)
    (done : answer n t ≠ idk) : answer n u = answer n t := by
  cases e : answer n t with
  | idk => exact (done e).elim
  | yes =>
    obtain ⟨p,h,m,d⟩ := yes_iff.mp e
    exact yes_iff.mpr ⟨p,h,add _ m,d⟩
  | no =>
    obtain ⟨h,all⟩ := (no_exactly big).mp e
    exact (no_exactly big).mpr ⟨h,fun p hp => add _ (all p hp)⟩

def blank : Marks := fun _ => False
def firstThree : Marks := fun p => p = 2 ∨ p = 3 ∨ p = 5

private theorem first_three_miss : ∀ p, firstThree p → ¬ p ∣ 49 := by
  intro p h
  rcases h with rfl|rfl|rfl <;> decide

theorem forty_nine :
    answer 49 blank = idk ∧ ¬ Attempted 49 blank ∧
    answer 49 firstThree = idk ∧ Attempted 49 firstThree ∧
    answer 49 (fun p => firstThree p ∨ p = 7) = yes := by
  have due : Due 49 7 := ⟨seven,by decide⟩
  exact ⟨idk_iff.mpr ⟨fun _ _ f => False.elim f,7,due,fun h => h⟩,
    fun ⟨_,_,f⟩ => f, idk_iff.mpr ⟨fun p _ => first_three_miss p,7,due,by simp [firstThree]⟩,
    ⟨2,⟨two,by decide⟩,.inl rfl⟩,yes_iff.mpr ⟨7,due,.inr rfl,by decide⟩⟩

theorem forty_seven : answer 47 firstThree = no ∧ answer 47 blank = idk := by
  have complete : Complete 47 firstThree := by
    rintro p ⟨hp,sq⟩
    have low := hp.1
    have high : p < 7 := by
      by_cases h : 7 ≤ p
      · have := Nat.mul_le_mul h h
        omega
      · omega
    have ne4 : p ≠ 4 := by
      rintro rfl
      have := hp.2 2 2 rfl
      omega
    have ne6 : p ≠ 6 := by
      rintro rfl
      have := hp.2 2 3 rfl
      omega
    unfold firstThree
    omega
  refine ⟨no_iff.mpr ⟨?_,complete⟩,idk_iff.mpr ⟨fun _ _ f => False.elim f,
    2,⟨two,by decide⟩,fun f => f⟩⟩
  rintro ⟨p,_,mark,hit⟩
  rcases mark with rfl|rfl|rfl <;> revert hit <;> decide

/-- A bare answer cannot tell whether anyone tried, even for the fixed
    number 49. For recovering just this fact, two marks are necessary.
    They say nothing about which tests occurred or whether they were honest. -/
theorem needs_two_marks {M : Type} (mark : Marks → M) (decode : Answer → M → Prop)
    (accurate : ∀ t, decode (answer 49 t) (mark t) ↔ Attempted 49 t) :
    mark blank ≠ mark firstThree := by
  obtain ⟨before,untried,after,tried,_⟩ := forty_nine
  intro eq
  have h := (accurate firstThree).mpr tried
  rw [after,← before,← eq] at h
  exact untried ((accurate blank).mp h)

noncomputable def bit (n : Nat) (t : Marks) : Bool := by
  classical
  exact decide (Attempted n t)

theorem one_bit_suffices (n : Nat) (t : Marks) :
    bit n t = true ↔ Attempted n t := by
  simp [bit]

/-- The unit sits outside the trial protocol's domain. -/
theorem one_is_empty :
    List.prod [] = 1 ∧ Finished [] ∧ ¬ Prime 1 ∧
    ¬ ∃ a b : Nat, 2 ≤ a ∧ 2 ≤ b ∧ 1 = a*b := by
  refine ⟨rfl,by simp [Finished],fun h => (by decide : ¬ 2 ≤ 1) h.1,?_⟩
  rintro ⟨a,b,ha,hb,e⟩
  have := Nat.mul_le_mul ha hb
  omega

end BreakIt.Report

namespace BreakIt.Attack

open Shop

/-!
## Can you break it?

All seven displays of 24 are different, even up to reordering.
Only three of the six transitions have a one-piece witness.
-/

def displays : List (List Nat) :=
  [[24], [2,12], [3,8], [4,6], [2,2,6], [2,3,4], [2,2,2,3]]

theorem seven_displays :
    displays.length = 7 ∧
    displays.Pairwise (fun x y => ¬ x.Perm y) ∧
    ∀ xs ∈ displays, Sound xs ∧ xs.prod = 24 := by
  unfold Sound displays
  decide

/-- One verdict per transition, in the order the trays were shown. -/
inductive Checked : List (List Nat) → List Bool → Prop where
  | last (xs) : Checked [xs] []
  | yes {xs ys rest flags} : Split xs ys → Checked (ys :: rest) flags →
      Checked (xs :: ys :: rest) (true :: flags)
  | no {xs ys rest flags} : ¬ Split xs ys → Checked (ys :: rest) flags →
      Checked (xs :: ys :: rest) (false :: flags)

theorem same_size {xs ys : List Nat} (eq : xs.length = ys.length) : ¬ Split xs ys := by
  intro move
  have := (step_law move).2.1
  omega

theorem verdicts : Checked displays [true,false,false,true,false,true] := by
  have last : [2,3,4].Perm [4,2,3] := by decide
  exact .yes ⟨2,12,[],by decide,by decide,.refl _,.refl _⟩
    (.no (same_size rfl)
    (.no (same_size rfl)
    (.yes ⟨2,2,[6],by decide,by decide,.refl _,.refl _⟩
    (.no (same_size rfl)
    (.yes ⟨2,2,[2,3],by decide,by decide,last,.refl _⟩ (.last _))))))

/-- Six transitions cannot be six genuine binary splits. -/
theorem over_budget : ∀ ys, ¬ Run [24] 6 ys := by
  intro ys run
  exact (by decide : ¬ 2^(6+1) ≤ (24 : Nat)) (from_one (by decide) run).1

/-- The same endpoints can be connected in three genuine moves. -/
theorem honest_route : Run [24] 3 [2,2,2,3] :=
  .next (u := [4,6]) ⟨4,6,[],by decide,by decide,.refl _,.refl _⟩
    (.next (u := [2,2,6]) ⟨2,2,[6],by decide,by decide,.refl _,.refl _⟩
      (.next ⟨2,3,[2,2],by decide,by decide,by decide,by decide⟩ (.stop _)))

/-- Splitting one member of a tray of size at least two leaves a bystander. -/
theorem bystander {xs ys : List Nat} (size : 2 ≤ xs.length) (move : Split xs ys) :
    ∃ x, x ∈ xs ∧ x ∈ ys := by
  obtain ⟨a,b,rest,_,_,before,after⟩ := move
  have keep : rest ≠ [] := by
    intro nil
    rw [before.length_eq,nil] at size
    exact (by decide : ¬ 2 ≤ (1 : Nat)) size
  obtain ⟨x,hx⟩ := rest.exists_mem_of_ne_nil keep
  exact ⟨x,before.mem_iff.mpr (by simp [hx]),after.mem_iff.mpr (by simp [hx])⟩

/-- The numerical accounts agree. Where did the untouched piece go? -/
theorem counterfeit :
    Sound [3,8] ∧ Sound [2,2,6] ∧
    [3,8].prod = [2,2,6].prod ∧ [2,2,6].length = [3,8].length + 1 ∧
    ¬ Split [3,8] [2,2,6] := by
  refine ⟨?_,?_,rfl,rfl,?_⟩
  · unfold Sound
    decide
  · unfold Sound
    decide
  · intro move
    obtain ⟨x,old,new⟩ := bystander (by decide) move
    simp at old new
    omega

/-- Here adjacent trays must differ even after reordering. -/
def Rewrite (xs ys : List Nat) : Prop :=
  Sound xs ∧ Sound ys ∧ xs.prod = ys.prod ∧ ¬ xs.Perm ys

/-- Removing the one-piece rule allows walks of every length.
    These walks revisit earlier trays, alternating between two of them. -/
theorem arbitrarily_long (n : Nat) : Rank.Walk Rewrite [24] n := by
  suffices Rank.Walk Rewrite [24] n ∧ Rank.Walk Rewrite [2,12] n from this.1
  have forward : Rewrite [24] [2,12] := by unfold Rewrite Sound; decide
  have back : Rewrite [2,12] [24] := by unfold Rewrite Sound; decide
  induction n with
  | zero => exact ⟨trivial,trivial⟩
  | succ n ih => exact ⟨⟨_,forward,ih.2⟩,⟨_,back,ih.1⟩⟩

end BreakIt.Attack

namespace BreakIt
open Shop

/-! ## The two jobs of a receipt

A count can certify termination while ignoring which piece changed.
A proposed pair and the untouched pieces carry the missing information. -/

def Growth (xs ys : List Nat) : Prop :=
  Sound xs ∧ Sound ys ∧ xs.prod = ys.prod ∧ xs.length < ys.length

theorem growth_counts_down : Rank.Falls Growth room := by
  rintro xs ys ⟨_,ok,prod,more⟩
  have fits := capacity ok
  unfold room
  rw [prod]
  omega

theorem weaker_rule_still_bounded {xs : List Nat} {n : Nat}
    (walk : Rank.Walk Growth xs n) : n ≤ room xs :=
  Rank.length_le growth_counts_down walk

theorem growth_is_weaker :
    (∀ xs ys, Sound xs → Split xs ys → Growth xs ys) ∧
    (Growth [3,8] [2,2,6] ∧ ¬ Split [3,8] [2,2,6]) := by
  constructor
  · intro xs ys ok s
    obtain ⟨prod,len,carry⟩ := step_law s
    exact ⟨ok,carry ok,prod.symm,by omega⟩
  · obtain ⟨a,b,c,d,e⟩ := Attack.counterfeit
    exact ⟨⟨a,b,c,by omega⟩,e⟩

/-- Complete and sound test for one genuine split, given matching products
    and one extra factor. The common untouched tray has size old length minus one.
    Repetitions count. -/
theorem untouched_iff {xs ys : List Nat} (ok : Sound ys) (eq : xs.prod = ys.prod) :
    Split xs ys ↔ ∃ old a b rest, xs.Perm (old :: rest) ∧ ys.Perm (a :: b :: rest) := by
  constructor
  · rintro ⟨a,b,r,_,_,x,y⟩
    exact ⟨_,a,b,r,x,y⟩
  · rintro ⟨old,a,b,r,x,y⟩
    have ha := ok a (y.mem_iff.mpr (by simp))
    have hb := ok b (y.mem_iff.mpr (by simp))
    have tail : Sound r := fun c m => ok c (y.mem_iff.mpr (by simp [m]))
    have pos := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) (product_bound tail)
    rw [perm_product x,perm_product y,List.prod,List.prod,List.prod,← Nat.mul_assoc] at eq
    have exactSplit : old = a*b := Nat.eq_of_mul_eq_mul_right pos eq
    exact ⟨a,b,r,ha,hb,exactSplit ▸ x,y⟩

/-- The final report and the physical move agree when the report is settled. -/
theorem certified_yes {n : Nat} {t : Report.Marks}
    (yes : Report.answer n t = .yes) : ∃ p q : Nat, t p ∧ Split [n] [p,q] := by
  obtain ⟨p,q,mark,prime,hq,eq⟩ := Report.yes_has_witness yes
  exact ⟨p,q,mark,p,q,[],prime.1,hq,by rw [eq],.refl _⟩

theorem certified_no {n : Nat} {t : Report.Marks} (big : 2 ≤ n) :
    Report.answer n t = .no ↔ (¬ ∃ ys, Split [n] ys) ∧ Report.Complete n t := by
  rw [Report.no_exactly big,← at_rest (singleton big)]
  simp [Finished]

end BreakIt
