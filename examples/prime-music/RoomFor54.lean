import PrimeRhythm

/- The three audible voices of PrimeRhythm.stack, with no search bound on
   the starting integer. Part I proves the 54-beat obstruction directly.
   Part II counts candidates for all starting residues simultaneously. -/
namespace RoomFor54
open SixBeats PrimeRhythm

/-- Number of positions congruent to 1 or 5 modulo 6 strictly before n. -/
def seats (n : Nat) := (n+4)/6 + n/6

theorem seat_count {s t : Nat} (hs : 4 ≤ s) (ht : s ≤ t) :
    tally prime t + seats s ≤ tally prime s + seats t := by
  induction ht with
  | refl => exact Nat.le_refl _
  | @step x l ih =>
    change s ≤ x at l
    rw [tick]
    unfold seats at *
    cases p : prime x with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
    | true =>
      have a := odd_prime _ p
      have b := (mod_three _ p).2
      have a' : x % 2 ≠ 0 := by omega
      have b' : x % 3 ≠ 0 := by omega
      simp only [↓reduceIte]
      rcases (show x%6 = 1 ∨ x%6 = 5 by omega) with u|u <;> omega

/-- An elementary obstruction with no repetition hypothesis. The next
number 25 modulo 30 occupies one of the eighteen seats but is composite. -/
theorem seventeen_seats (s : Nat) (hs : 4 ≤ s) : hits prime s 54 ≤ 17 := by
  let y := 30 * ((s+4)/30) + 25
  have sy : s ≤ y := by dsimp [y]; omega
  have endY : y+1 ≤ s+54 := by dsimp [y]; omega
  have no : prime y = false := by
    cases p : prime y
    · rfl
    · simp only [prime,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at p
      have e := p.2 5
      dsimp [y] at e
      omega
  have a := seat_count hs sy
  have b := seat_count (s:=y+1) (by omega) endY
  have lost : seats (y+1) = seats y+1 := by unfold seats; dsimp [y]; omega
  have room : seats (s+54) = seats s+18 := by unfold seats; omega
  rw [tick prime y, no] at b
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at b
  unfold hits
  omega

theorem compressed_eq (s w : Nat) :
    hits prime (tally prime s+1) (hits prime s w) = hits (together prime) s w := by
  unfold hits
  rw [show tally prime s + 1 + (tally prime (s+w)-tally prime s) =
        tally prime (s+w) + 1 by have := ordered prime (show s ≤ s+w by omega); omega,
      primetally, primetally, count_together, count_together]

/-- The compressed bar must contain at least six prime ranks. -/
theorem compressed_six {s w : Nat} (a : stack 3 s w) :
    6 ≤ hits prime (tally prime s+1) (hits prime s w) := by
  obtain ⟨l,hl⟩ := a 0 (by decide)
  obtain ⟨m,hm⟩ := a 1 (by decide)
  obtain ⟨t,ht⟩ := a 2 (by decide)
  rw [second_eq] at m hm
  rw [third_eq] at t ht
  have joint := three_tracks l m t hl hm ht
  rw [compressed_eq]
  omega

theorem eighteen_required {s w : Nat} (a : stack 3 s w) : 18 ≤ hits prime s w := by
  have size := (geometry (n:=0) (compress a)).2.2
  have enough := compressed_six a
  omega

theorem short_proof (s : Nat) : ¬ stack 3 s 54 := by
  intro h
  have need := eighteen_required h
  have room := seventeen_seats s (geometry (n:=1) h).1
  omega

/- Part II. Each digit occupies ten bits. -/

/-- Ones at bit positions 0, k, 2k, ... . Use shifts in the closed computation. -/
def stripe (k n : Nat) := ((1 <<< (k*n)) - 1) / ((1 <<< k) - 1)

theorem stripe_zero (k : Nat) : stripe k 0 = 0 := by simp [stripe]

theorem stripe_id {k : Nat} (hk : 0 < k) (n : Nat) :
    2^(k*n) = (2^k - 1) * stripe k n + 1 := by
  have a := Nat.one_lt_two_pow (n:=k) (by omega)
  induction n with
  | zero => simp [stripe_zero]
  | succ n ih =>
    have b : 2^(k*(n+1)) =
        (2^k - 1) * (2^k * stripe k n + 1) + 1 := by
      rw [Nat.mul_succ, Nat.pow_add, ih, Nat.add_mul, Nat.one_mul,
        Nat.mul_add (2^k - 1), Nat.mul_one, Nat.mul_right_comm (2^k - 1),
        Nat.mul_assoc (2^k - 1)]
      omega
    have t : stripe k (n+1) = 2^k * stripe k n + 1 := by
      unfold stripe at *
      rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.one_mul,Nat.one_mul]
      simp only [Nat.shiftLeft_eq, Nat.one_mul] at b ⊢
      rw [b, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega)]
    rw [t, b]

theorem stripe_succ {k : Nat} (hk : 0 < k) (n : Nat) :
    stripe k (n+1) = 2^k * stripe k n + 1 := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^k-1 from
    Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega)))
  have a := stripe_id hk (n+1)
  rw [Nat.mul_succ, Nat.pow_add, stripe_id hk n, Nat.add_mul, Nat.one_mul,
    Nat.mul_right_comm (2^k - 1), Nat.mul_assoc (2^k - 1)] at a
  rw [Nat.mul_add (2^k-1),Nat.mul_one]
  have := Nat.one_lt_two_pow (n:=k) (by omega)
  omega

theorem stripe_at {k : Nat} (hk : 0 < k) (n j : Nat) (hj : j < n) :
    (stripe k n).testBit (k*j) = true := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [stripe_succ hk, Nat.testBit_two_pow_mul_add _ (Nat.one_lt_two_pow (by omega))]
    cases j with
    | zero => simp [hk]
    | succ j =>
      rw [Nat.mul_succ, ite_eq_right (by omega), Nat.add_sub_cancel]
      exact ih j (by omega)

theorem stripe_only {k : Nat} (hk : 0 < k) (n i : Nat)
    (h : (stripe k n).testBit i = true) : k ∣ i := by
  induction n generalizing i with
  | zero => simp [stripe_zero] at h
  | succ n ih =>
    rw [stripe_succ hk, Nat.testBit_two_pow_mul_add _ (Nat.one_lt_two_pow (by omega))] at h
    split at h
    next =>
      have z : (1 : Nat) = 2^0 := by decide
      rw [z,Nat.testBit_two_pow,decide_eq_true_eq] at h
      rw [← h]
      exact Nat.dvd_zero _
    next le =>
      have hx := ih (i-k) h
      exact Nat.sub_add_cancel (show k ≤ i by omega) ▸ Nat.dvd_add hx (Nat.dvd_refl k)

def digit (x i : Nat) := (x >>> (10*i)) % 1024

theorem digit_bit (x i k : Nat) (h : k < 10) :
    (digit x i).testBit k = x.testBit (10*i+k) := by
  change ((x >>> (10*i)) % 2^10).testBit k = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [h]

theorem d0 (x : Nat) : digit x 0 = x % 1024 := by simp [digit]

theorem ds (x i : Nat) : digit x (i+1) = digit (x / 1024) i := by
  unfold digit
  rw [show 10*(i+1)=10+10*i by omega, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow x 10]

theorem add_digit (x y : Nat) (h : ∀ j, digit x j + digit y j < 1024)
    (i : Nat) : digit (x+y) i = digit x i + digit y i := by
  induction i generalizing x y with
  | zero =>
    have k := h 0
    rw [d0,d0] at k
    rw [d0,d0,d0, Nat.add_mod, Nat.mod_eq_of_lt k]
  | succ i ih =>
    have k := h 0
    rw [d0,d0] at k
    have split : (x+y)/1024 = x/1024 + y/1024 := by omega
    rw [ds,ds,ds,split]
    exact ih _ _ (fun j => by rw [← ds,← ds]; exact h _)

theorem repeated_digit (v n i : Nat) (h : v < 1024) :
    digit (v * stripe 10 n) i = if i < n then v else 0 := by
  induction n generalizing i with
  | zero => simp [stripe_zero, digit]
  | succ n ih =>
    have eq : v * stripe 10 (n+1) = 1024 * (v * stripe 10 n) + v := by
      rw [stripe_succ (by decide),Nat.mul_add, Nat.mul_one, Nat.mul_left_comm v]
    rw [eq]
    cases i with
    | zero => rw [d0]; simp; omega
    | succ i =>
      rw [ds, Nat.mul_add_div (by decide), Nat.div_eq_of_lt h, Nat.add_zero, ih]
      simp

theorem and_digit (x y i : Nat) :
    digit (x &&& y) i = digit x i &&& digit y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  by_cases h : j < 10
  · rw [digit_bit _ _ _ h,digit_bit _ _ _ h,digit_bit _ _ _ h,Nat.testBit_and]
  · have low (a : Nat) : (digit a i).testBit j = false := by
      apply Nat.testBit_lt_two_pow
      exact Nat.lt_of_lt_of_le (show digit a i < 2^10 from Nat.mod_lt _ (by decide))
        (Nat.pow_le_pow_right (by decide) (by omega))
    simp only [low,Bool.false_and]

/-- The i-th digit is the number of surviving columns in a window ending at i. -/
def mix (x w : Nat) := x * stripe 10 w

theorem mix_succ (x w : Nat) : mix x (w+1) = x + 1024 * mix x w := by
  unfold mix
  rw [stripe_succ (by decide), Nat.mul_add, Nat.mul_one, Nat.mul_left_comm x, Nat.add_comm]

theorem digit_left (x i : Nat) : digit (1024*x) (i+1) = digit x i := by
  rw [ds, Nat.mul_div_cancel_left _ (by decide)]

theorem mix_bound {x : Nat} (h : ∀ i, digit x i ≤ 1)
    (w : Nat) (hw : w < 1024) (i : Nat) : digit (mix x w) i ≤ w := by
  induction w generalizing i with
  | zero => simp [mix,stripe_zero,digit]
  | succ w ih =>
    have k (j : Nat) : digit (1024*mix x w) j ≤ w := by
      cases j with
      | zero => simp [d0]
      | succ j => rw [digit_left]; exact ih (by omega) j
    rw [mix_succ, add_digit _ _ (fun j => by have := k j; have := h j; omega)]
    have := h i
    have := k i
    omega

theorem mix_column {x : Nat} (h : ∀ i, digit x i ≤ 1) (i w : Nat) (hw : w+1 < 1024) :
    digit (mix x (w+1)) (i+1) = digit x (i+1) + digit (mix x w) i := by
  rw [mix_succ, add_digit, digit_left]
  intro j
  have f := h j
  cases j with
  | zero => rw [d0 (1024*_)] ; simp; omega
  | succ j =>
    rw [digit_left]
    have := mix_bound h w (by omega) j
    omega

/-- Add 512-cap to each lane. No carry crosses a lane. The top bit detects
any lane at or above cap. -/
def passes (x w lanes cap : Nat) : Bool :=
  ((mix x w + (512-cap) * stripe 10 lanes) &&& (stripe 10 lanes <<< 9)) == 0

theorem passes_bound {x w n cap : Nat} (h : ∀ i, digit x i ≤ 1)
    (small : w < 512) (limit : cap ≤ 512) (ok : passes x w n cap = true)
    (j : Nat) (hj : j < n) : digit (mix x w) j < cap := by
  let bias := (512-cap) * stripe 10 n
  have d (i : Nat) : digit bias i = if i < n then 512-cap else 0 :=
    repeated_digit _ _ _ (by omega)
  have c (i : Nat) : digit (mix x w) i + digit bias i < 1024 := by
    rw [d]
    have := mix_bound h w (by omega) i
    split <;> omega
  have m : (mix x w + bias) &&& (stripe 10 n <<< 9) = 0 := by simpa [passes,bias] using ok
  have bit := congrArg (fun y : Nat => y.testBit (10*j+9)) m
  change (_ &&& _ : Nat).testBit _ = (0 : Nat).testBit _ at bit
  rw [Nat.testBit_and,Nat.testBit_shiftLeft, Nat.add_sub_cancel,
    stripe_at (by decide) n j hj, ← digit_bit _ _ _ (by decide),
    Nat.zero_testBit, add_digit _ _ c, d, ite_eq_left hj] at bit
  have good : decide (10*j+9 ≥ 9) = true := by simp
  simp only [good,Bool.and_true] at bit
  have e (u : Nat) (hu : u < 1024) (b : u.testBit 9 = false) : u < 512 := by
    by_cases l : 512 ≤ u
    · have f := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (i:=9) l hu
      simp [f] at b
    · omega
  have v := e _ (by have := mix_bound h w (by omega) j; omega) bit
  omega

def blocked : List Nat → Nat → Nat
  | [], _ => 0
  | q :: qs, n => stripe (10*q) (n/q+1) ||| blocked qs n

def candidates (qs : List Nat) (m w : Nat) : Nat :=
  let z := stripe 10 (m+w)
  let b := blocked qs (m+3*w)
  z &&& (z ^^^ (b ||| (b >>> (10*w)) ||| (b >>> (10*(w+w)))))

def fits (qs : List Nat) (m w cap : Nat) : Bool :=
  passes (candidates qs m w) w (m+w) cap

/-- A supplied period must be a multiple of every trial divisor. -/
def covers (qs : List Nat) (m : Nat) : Prop :=
  ∀ q ∈ qs, 2 ≤ q ∧ q ≤ 17 ∧ m % q = 0

theorem clear {qs : List Nat} {m s : Nat} (ok : covers qs m) (hs : 17 < s)
    (n j : Nat) (p : prime (s+j) = true) :
    (blocked qs n).testBit (10*(s%m+j)) = false := by
  induction qs with
  | nil => simp [blocked]
  | cons q qs ih =>
    have head := ok q (by simp)
    have tail := ih (fun v hv => ok v (List.mem_cons_of_mem _ hv))
    rw [blocked, Nat.testBit_or, tail, Bool.or_false]
    cases bit : (stripe (10*q) (n/q+1)).testBit (10*(s%m+j)) with
    | false => rfl
    | true =>
      have div := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 10)
        (stripe_only (k:=10*q) (by omega) _ _ bit)
      have e := Nat.mod_eq_zero_of_dvd div
      rw [Nat.add_mod, Nat.mod_mod_of_dvd s (Nat.dvd_of_mod_eq_zero head.2.2),
          ← Nat.add_mod] at e
      simp only [prime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                  List.mem_range] at p
      have := p.2 q (by omega)
      omega

theorem one_slot (qs : List Nat) (m w i : Nat) :
    digit (candidates qs m w) i ≤ 1 := by
  have bound : digit (stripe 10 (m+w)) i ≤ 1 := by
    have k := repeated_digit 1 (m+w) i (by decide)
    rw [Nat.one_mul] at k
    rw [k]
    split <;> omega
  unfold candidates
  rw [and_digit]
  exact Nat.le_trans Nat.and_le_left bound

theorem location {s w m : Nat} {qs : List Nat} (hm : 0 < m)
    (ok : covers qs m) (hs : 17 < s) (loop : triple prime s w)
    (j : Nat) (hj : j < w) (p : prime (s+j) = true) :
    digit (candidates qs m w) (s%m+j) = 1 := by
  have p₁ := (loop (s+j) (by omega) (by omega)).trans p
  have p₂ := (loop (s+j+w) (by omega) (by omega)).trans p₁
  rw [Nat.add_assoc] at p₁
  rw [show s+j+w+w=s+(j+(w+w)) by omega] at p₂
  have y : (digit (candidates qs m w) (s%m+j)).testBit 0 = true := by
    rw [digit_bit _ _ _ (by decide),Nat.add_zero]
    have less : s%m+j < m+w := by have := Nat.mod_lt s hm; omega
    unfold candidates
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or,Nat.testBit_or,
        Nat.testBit_shiftRight, Nat.testBit_shiftRight, stripe_at (by decide) _ _ less,
        show 10*w+10*(s%m+j)=10*(s%m+(j+w)) by omega,
        show 10*(w+w)+10*(s%m+j)=10*(s%m+(j+(w+w))) by omega,
        clear ok hs _ _ p, clear ok hs _ _ p₁, clear ok hs _ _ p₂]
    rfl
  rw [Nat.testBit_zero, decide_eq_true_eq] at y
  have := one_slot qs m w (s%m+j)
  omega

theorem fit_bound {s w m cap : Nat} {qs : List Nat} (hm : 0 < m)
    (ok : covers qs m) (hs : 17 < s) (loop : triple prime s w)
    (pos : 0 < w) (lim : w < 512) (bound : cap ≤ 512) (test : fits qs m w cap = true) :
    hits prime s w < cap := by
  let x := candidates qs m w
  have tiny : ∀ i, digit x i ≤ 1 := one_slot qs m w
  have walk (n : Nat) (u : n+1 ≤ w) :
      tally prime (s+(n+1)) ≤ tally prime s + digit (mix x (n+1)) (s%m+n) := by
    induction n with
    | zero =>
      have unit : mix x 1 = x := by rw [mix_succ]; simp [mix,stripe_zero]
      rw [tick, unit]
      cases h : prime s
      · simp
      · have h₀ : digit x (s%m+0) = 1 := location hm ok hs loop 0 pos h
        rw [h₀]
        simp
    | succ n ih =>
      have z := ih (by omega)
      have step : (if prime (s+(n+1)) then 1 else 0) ≤ digit x (s%m+(n+1)) := by
        split
        next p => exact Nat.le_of_eq (location hm ok hs loop _ (by omega) p).symm
        next => omega
      rw [show s+(n+1+1)=s+(n+1)+1 by omega, tick,
          show s%m+(n+1)=s%m+n+1 by omega, mix_column tiny _ _ (by omega)]
      rw [show s%m+(n+1)=s%m+n+1 by omega] at step
      omega
  have seen := walk (w-1) (by omega)
  rw [Nat.sub_add_cancel pos] at seen
  have less : s%m+(w-1) < m+w := by have := Nat.mod_lt s hm; omega
  have upper := passes_bound tiny lim bound test _ less
  unfold hits
  omega

/-- Cheap sieves first. Harder periods need extra divisors. -/
def wheel (w : Nat) : Nat × List Nat :=
  if w = 390 then (39270, [2,3,5,7,11,17])
  else if w = 330 ∨ w = 360 ∨ w = 420 then (30030, [2,3,5,7,11,13])
  else if w = 30 ∨ w = 210 ∨ w = 270 ∨ w = 300 ∨ w = 378 then (2310, [2,3,5,7,11])
  else (210, [2,3,5,7])

theorem wheel_ok (w : Nat) : 0 < (wheel w).1 ∧ covers (wheel w).2 (wheel w).1 := by
  unfold wheel covers
  split
  · decide
  split
  · decide
  split <;> decide

/-- Strict upper limits chosen to discharge the relevant cases. -/
def cap (w : Nat) :=
  if w < 42 ∨ w = 48 ∨ w = 54 then 6
  else if w = 42 then 7
  else if w = 420 then 60
  else 42

def checked (w : Nat) := fits (wheel w).2 (wheel w).1 w (cap w)

-- 18, 24, ... , 420. Each closed test handles all starting residues.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem capacity_table : ∀ i : Fin 68, checked (18 + 6*i.val) = true := by
  decide +kernel

def earlyPrimes : List Nat := [17,19,23,29,31,37]

-- Protect the exceptions x = q. Every earlier start in range would have to
-- reproduce all six of these primes one bar later, and no such width does.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem early_table : ∀ i : Fin 68,
    (earlyPrimes.all (fun x => prime (x + (18+6*i.val)))) = false := by
  decide +kernel

theorem upper {s w : Nat} (start : 4 ≤ s) (lo : 18 ≤ w) (hi : w ≤ 420)
    (six : w % 6 = 0) (loop : triple prime s w) : hits prime s w < cap w := by
  let i : Fin 68 := ⟨w/6-3, by omega⟩
  have eq : 18+6*i.val = w := by dsimp [i]; omega
  have hs : 17 < s := by
    by_cases l : s ≤ 17
    · have no := early_table i
      rw [eq] at no
      have all : earlyPrimes.all (fun x => prime (x+w)) = true := by
        rw [List.all_eq_true]
        intro x member
        have bounds : ∀ y ∈ earlyPrimes, 17 ≤ y ∧ y ≤ 37 ∧ prime y = true := by
          unfold earlyPrimes
          decide
        obtain ⟨a,b,p⟩ := bounds x member
        exact (loop x (by omega) (by omega)).trans p
      simp [all] at no
    · omega
  have cert := capacity_table i
  rw [eq] at cert
  have ok := wheel_ok w
  exact fit_bound ok.1 ok.2 hs loop (by omega) (by omega)
    (by
      unfold cap
      split
      · decide
      split
      · decide
      split <;> decide) cert

/-- Six actual low hits require room for at least 42 slots. -/
theorem needs_42 {s w : Nat} (a : stack 2 s w) (many : 6 ≤ hits prime s w) :
    42 ≤ w := by
  obtain ⟨start,six,size⟩ := geometry (n:=0) a
  by_cases enough : 42 ≤ w
  · exact enough
  have u := upper start (by omega) (by omega) six (a 0 (by decide)).1
  rw [cap, ite_eq_left (by omega)] at u
  omega

/-- The middle score is itself a two-voice triple with at least six low hits. -/
theorem low_hits {s w : Nat} (a : stack 3 s w) : 42 ≤ hits prime s w :=
  needs_42 (compress a) (compressed_six a)

/-- All natural starts, any bar length, all three voices audible. -/
theorem three_need_420 {s w : Nat} (a : stack 3 s w) : 420 ≤ w := by
  have amount := low_hits a
  obtain ⟨start,six,size⟩ := geometry (n:=1) a
  by_cases enough : 420 ≤ w
  · exact enough
  have u := upper start (by omega) (by omega) six (a 0 (by decide)).1
  unfold cap at u
  split at u
  · omega
  split at u
  · omega
  split at u <;> omega

theorem no_54 (s : Nat) : ¬ stack 3 s 54 := by
  intro h
  have := three_need_420 h
  omega

/-- An implication at the new boundary, not an example attaining it.
After compression, the only remaining widths are 42 and then 6. -/
theorem at_420 {s : Nat} (a : stack 3 s 420) :
    hits prime s 420 = 42 ∧ hits (together prime) s 420 = 6 := by
  have amount := low_hits a
  have inner := compressed_six a
  have compressed := compress a
  obtain ⟨start,_,_⟩ := geometry (n:=1) a
  have bar := upper (w:=420) start (by decide) (by decide) (by decide) (a 0 (by decide)).1
  change hits prime s 420 < 60 at bar
  obtain ⟨start',multiple,_⟩ := geometry (n:=0) compressed
  have small := upper (w:=hits prime s 420) start' (by omega) (by omega) multiple
    (compressed 0 (by decide)).1
  have width : hits prime s 420 = 42 := by
    by_cases rem : hits prime s 420 = 48 ∨ hits prime s 420 = 54
    · rw [cap, ite_eq_left (by omega)] at small
      omega
    · omega
  have capacity : cap (hits prime s 420) = 7 := by rw [width]; decide
  rw [capacity] at small
  rw [← compressed_eq]
  exact ⟨width, by omega⟩

theorem more_voices (k : Nat) {s w : Nat} (a : stack (k+3) s w) :
    420 * 3^k ≤ w := by
  induction k generalizing s w with
  | zero => simpa using (three_need_420 a)
  | succ k ih =>
    have lower := ih (compress (n:=k+3) a)
    have bound := (geometry (n:=k+2) a).2.2
    rw [Nat.pow_succ]
    omega

end RoomFor54

#print axioms RoomFor54.seventeen_seats
#print axioms RoomFor54.short_proof
#print axioms RoomFor54.capacity_table
#print axioms RoomFor54.low_hits
#print axioms RoomFor54.no_54
#print axioms RoomFor54.three_need_420
#print axioms RoomFor54.at_420
#print axioms RoomFor54.more_voices
