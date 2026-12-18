/- Any bar length and any placement of hits. From the six-beat study. -/
import SixBeats

namespace PrimeRhythm
open SixBeats

abbrev Track := Nat → Bool

/-- Hits strictly before t. This makes arbitrary bar boundaries convenient. -/
def tally (f : Track) : Nat → Nat
  | 0 => 0
  | i+1 => tally f i + if f i then 1 else 0

theorem tick (f : Track) (i : Nat) :
    tally f (i+1) = tally f i + if f i then 1 else 0 := rfl

def hits (f : Track) (s w : Nat) := tally f (s+w) - tally f s

/-- Count through the current beat, including that beat. -/
def high (f : Track) (x : Nat) := prime (tally f (x+1))

def heard (f : Track) (s w : Nat) :=
  ∃ x, s ≤ x ∧ x < s+w ∧ f x = true

/-- Equality of the first and second, and of the second and third copies. -/
def triple (f : Track) (s w : Nat) :=
  ∀ x, s ≤ x → x < s+2*w → f (x+w) = f x

theorem ordered (f : Track) {i j : Nat} (h : i ≤ j) :
    tally f i ≤ tally f j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [tick]; omega

theorem bar_sum (f : Track) (s w : Nat) :
    tally f (s+w) = tally f s + hits f s w := by
  have := ordered f (show s ≤ s+w by omega)
  unfold hits
  omega

/-- Comparing the same position in two successive copies advances the count
by the number of hits in a whole bar, including when the bar opens on a rest. -/
theorem shift {f : Track} {s w : Nat} (e : triple f s w) {x : Nat}
    (lo : s ≤ x) (hi : x ≤ s+2*w) :
    tally f (x+w) = tally f x + hits f s w := by
  induction lo with
  | refl => exact bar_sum f s w
  | @step x le ih =>
    rw [show x+1+w = x+w+1 by omega, tick, tick f x, e x le (by omega)]
    have := ih (by omega)
    omega

/-- No skipped positive rank between the two tallies. -/
theorem reaches (f : Track) {i j k : Nat}
    (a : tally f i < k) (b : k ≤ tally f j) :
    ∃ x, i ≤ x ∧ x < j ∧ tally f (x+1) = k := by
  induction j with
  | zero => simp [tally] at b; omega
  | succ j ih =>
    by_cases h : k ≤ tally f j
    · obtain ⟨x,hx,hy,hz⟩ := ih h
      exact ⟨x,hx,by omega,hz⟩
    have le : i ≤ j := by
      by_cases le : i ≤ j
      · exact le
      · have := ordered f (show j+1 ≤ i by omega)
        omega
    have one : tally f (j+1) ≤ tally f j + 1 := by rw [tick]; split <;> omega
    exact ⟨j,le,by omega,by omega⟩

theorem odd_prime (n : Nat) (h : prime n = true) :
    n % 2 = 0 → n = 2 := by
  simp only [prime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
             List.mem_range] at h
  have := h.2 2
  omega

/-- The modular obstruction works on either the integer or the count axis. -/
theorem stride {k d : Nat} (a : prime k = true) (b : prime (k+d) = true)
    (c : prime (k+d+d) = true) : d % 2 = 0 ∧ (d % 3 = 0 ∨ k = 3) := by
  have h₁ := mod_three _ a
  have h₂ := mod_three _ b
  have h₃ := mod_three _ c
  have g₁ := odd_prime _ a
  have g₂ := odd_prime _ b
  have g₃ := odd_prime _ c
  have even : d % 2 = 0 := by omega
  refine ⟨even, ?_⟩
  by_cases zero : d % 3 = 0
  · exact .inl zero
  right
  have large : 2 ≤ d := by omega
  have j : (k+d) % 3 ≠ 0 := by omega
  have l : (k+d+d) % 3 ≠ 0 := by omega
  have rem : k % 3 = 0 := by
    rcases (show d % 3 = 1 ∨ d % 3 = 2 by omega) with h | h <;>
      rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with m | m | m <;> omega
  exact h₁.2 rem

theorem rank_stride {f : Track} {s w x : Nat}
    (a : triple f s w) (b : triple (high f) s w)
    (lo : s ≤ x) (hi : x < s+w) (p : high f x = true) :
    hits f s w % 2 = 0 ∧ (hits f s w % 3 = 0 ∨ tally f (x+1) = 3) := by
  have q := (b x lo (by omega)).trans p
  have r := (b (x+w) (by omega) (by omega)).trans q
  unfold high at p q r
  have h : tally f (x+w+1) = tally f (x+1) + hits f s w := by
    rw [show x+w+1 = x+1+w by omega, shift a (by omega) (by omega)]
  have j : tally f (x+w+w+1) = tally f (x+w+1) + hits f s w := by
    rw [show x+w+w+1 = x+w+1+w by omega, shift a (by omega) (by omega)]
  rw [j,h] at r
  rw [h] at q
  exact stride p q r

/-- A rhythm theorem for ANY binary track and its prime-count track.
If the first actually advances and the second sounds, either the number of
hits is a multiple of six, or the bar enters on hit three and has two hits. -/
theorem any_track {f : Track} {s w : Nat}
    (lo : triple f s w) (hi : triple (high f) s w)
    (pos : 0 < hits f s w) (sound : heard (high f) s w) :
    hits f s w % 6 = 0 ∨
      (tally f s = 2 ∧ hits f s w = 2 ∧ f s = true) := by
  obtain ⟨x,x₀,x₁,x₂⟩ := sound
  have even := (rank_stride lo hi x₀ x₁ x₂).1
  by_cases six : hits f s w % 6 = 0
  · exact .inl six
  right
  have unique : ∀ y, s ≤ y → y < s+w → high f y = true → tally f (y+1) = 3 := by
    intro y l u h
    have z := (rank_stride lo hi l u h).2
    omega
  have witness := unique x x₀ x₁ x₂
  have low := ordered f (show s ≤ x+1 by omega)
  have upper := ordered f (show x+1 ≤ s+w by omega)
  have inside : ∀ k, tally f s < k → k ≤ tally f (s+w) → prime k = true → k = 3 := by
    intro k a b p
    obtain ⟨v,u,l,hv⟩ := reaches f a b
    have hv' : high f v = true := by rw [high,hv,p]
    exact hv.symm.trans (unique v u l hv')
  have two : 2 ≤ tally f s := by
    by_cases h : tally f s < 2
    · have := inside 2 h (by omega) (by decide)
      contradiction
    · omega
  have five : tally f (s+w) < 5 := by
    by_cases h : 5 ≤ tally f (s+w)
    · have := inside 5 (by omega) h (by decide)
      contradiction
    · omega
  have total := bar_sum f s w
  have start : tally f s = 2 := by omega
  refine ⟨start, by omega, ?_⟩
  cases h : f s with
  | true => rfl
  | false =>
    have p : high f s = true := by simp [high, tick, h, start]; decide
    have z := unique s (by omega) (by omega) p
    simp [tick,h,start] at z

theorem primetally (x : Nat) : tally prime (x+1) = count x := by
  induction x with
  | zero => decide
  | succ x ih => rw [tick, ih, advance x]

theorem count_track (x : Nat) : high prime x = prime (count x) := by
  rw [high, primetally]

theorem rank_five (n : Nat) (p : prime n = true) (k : count n = 5) : n = 11 := by
  have l : 11 ≤ n := by
    by_cases a : n ≤ 10
    · have := monotone a
      have b : count 10 = 4 := by decide
      omega
    · omega
  have u : n < 13 := by
    by_cases a : 13 ≤ n
    · have := monotone a
      have b : count 13 = 6 := by decide
      omega
    · omega
  have h := odd_prime _ p
  omega

/-- The exceptional rank pattern forces both the start AND the length. -/
theorem exceptional {s w : Nat} (lo : triple prime s w) (hw : 0 < w)
    (h : tally prime s = 2 ∧ hits prime s w = 2 ∧ prime s = true) :
    s = 5 ∧ w = 6 := by
  obtain ⟨first, two, hs⟩ := h
  have next := (lo s (by omega) (by omega)).trans hs
  have k : count s = 3 := by rw [← primetally, tick, hs, first]; rfl
  have j : count (s+w) = 5 := by rw [← primetally, tick, next, bar_sum, first, two]; rfl
  have a := only_five _ hs k
  have b := rank_five _ next j
  omega

/-- No fixed width, phase, spacing or prescribed pattern. -/
theorem six_or_original {s w : Nat}
    (lo : triple prime s w) (hi : triple (high prime) s w)
    (pos : 0 < hits prime s w) (sound : heard (high prime) s w) :
    hits prime s w % 6 = 0 ∨ (s = 5 ∧ w = 6 ∧ hits prime s w = 2) := by
  have hw : 0 < w := by obtain ⟨x,l,u,_⟩ := sound; omega
  rcases any_track lo hi pos sound with a | b
  · exact .inl a
  · obtain ⟨x,y⟩ := exceptional lo hw b
    exact .inr ⟨x,y,b.2.1⟩

theorem hit_iff {s w : Nat} {f : Track} : 0 < hits f s w ↔ heard f s w := by
  constructor
  · intro p
    apply Classical.byContradiction
    intro none
    have flat : ∀ y, s ≤ y → y ≤ s+w → tally f y = tally f s := by
      intro y l
      induction l with
      | refl => exact fun _ => rfl
      | @step y h ih =>
        intro u
        have off : f y = false := by
          cases e : f y
          · rfl
          · exact False.elim (none ⟨y,h,by omega,e⟩)
        rw [tick, ih (by omega), off]
        simp
    have := flat (s+w) (by omega) (by omega)
    unfold hits at p
    omega
  · rintro ⟨x,l,u,p⟩
    have a := ordered f l
    have b := ordered f (show x+1 ≤ s+w by omega)
    rw [tick, p] at b
    simp at b
    unfold hits
    omega

theorem width_six {s w : Nat}
    (lo : triple prime s w) (hi : triple (high prime) s w)
    (pos : 0 < hits prime s w) (sound : heard (high prime) s w) : w % 6 = 0 := by
  have size : 2 ≤ hits prime s w := by
    have h := six_or_original lo hi pos sound
    omega
  have on : ∀ x, s ≤ x → x < s+w → prime x = true →
      w % 2 = 0 ∧ (w % 3 = 0 ∨ x = 3) := by
    intro x a b c
    have d := (lo x a (by omega)).trans c
    exact stride c d ((lo (x+w) (by omega) (by omega)).trans d)
  obtain ⟨x,l,u,p⟩ := hit_iff.mp pos
  have first := on x l u p
  by_cases h : w % 6 = 0
  · exact h
  have start : s = 3 := by
    by_cases e : s ≤ 2
    · have q := on 2 e (by omega) (by decide)
      omega
    · omega
  have finish : s+w ≤ 5 := by
    by_cases e : 5 < s+w
    · have q := on 5 (by omega) e (by decide)
      omega
    · omega
  have upper := ordered prime finish
  have e : tally prime 5 = 2 := by decide
  have f : tally prime s = 1 := by rw [start]; decide
  unfold hits at size
  omega

/-- A short count means fewer than six low hits, with no bound on length. -/
def light (s w : Nat) : Prop :=
  triple prime s w ∧ triple (high prime) s w ∧
  heard prime s w ∧ heard (high prime) s w ∧ hits prime s w < 6

theorem light_iff (s w : Nat) : light s w ↔ (s = 5 ∧ w = 6) := by
  constructor
  · rintro ⟨lo, hi, heardLo, heardHi, h⟩
    have p := hit_iff.mpr heardLo
    have := six_or_original lo hi p heardHi
    omega
  · rintro ⟨rfl,rfl⟩
    have t : ∀ x, 5 ≤ x → x < 5+2*6 →
        prime (x+6) = prime x ∧ high prime (x+6) = high prime x := by
      intro x a b
      have h : ∀ i : Fin 12, prime (5+i.val+6) = prime (5+i.val) ∧
                      high prime (5+i.val+6) = high prime (5+i.val) := by decide
      have hx := h ⟨x-5,by omega⟩
      simp only [show 5+(x-5) = x by omega] at hx
      exact hx
    exact ⟨fun x a b => (t x a b).1, fun x a b => (t x a b).2,
           ⟨5,by decide,by decide,by decide⟩, ⟨5,by decide,by decide,by decide⟩, by decide⟩

/-- A higher track can change between successive ticks only at a lower hit. -/
theorem change_needs_hit (f : Track) (x : Nat)
    (h : high f (x+1) ≠ high f x) : f (x+1) = true := by
  cases e : f (x+1)
  · exact False.elim (h (by simp [high, tick f (x+1), e]))
  · rfl

/-- Retain a hit only when the event and its prime rank coincide. -/
def together (f : Track) (x : Nat) := f x && high f x

theorem count_together (f : Track) (x : Nat) :
    tally (together f) x = count (tally f x) := by
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [tick, ih]
    unfold together high
    cases b : f x <;> simp [tick, b, advance]

theorem preserve {f : Track} {s w : Nat} (a : triple f s w) (b : triple (high f) s w) :
    triple (together f) s w := by
  intro i l u
  unfold together
  rw [a i l u, b i l u]

theorem rises {a b k : Nat} (l : a < k) (u : k ≤ b) (p : prime k = true) :
    count a < count b := by
  cases k with
  | zero => omega
  | succ k =>
    have f := monotone (show a ≤ k by omega)
    have g := monotone u
    rw [advance, p] at g
    simp at g
    omega

/-- Even a high note carried over an opening rest returns on a later hit. -/
theorem joint_hit {f : Track} {s w : Nat} (lo : triple f s w)
    (hi : triple (high f) s w) (pos : 0 < hits f s w) (sound : heard (high f) s w) :
    0 < hits (together f) s w := by
  obtain ⟨x,l,u,p⟩ := sound
  have a := ordered f (show s ≤ x+1 by omega)
  have b := ordered f (show x+1 ≤ s+w by omega)
  have h : count (tally f s) < count (tally f (s+w)) := by
    by_cases z : tally f s < tally f (x+1)
    · exact rises z b p
    have q := (hi x l (by omega)).trans p
    have same : tally f (x+w+1) = tally f (s+w) := by
      rw [show x+w+1=x+1+w by omega, shift lo (by omega) (by omega)]
      have := bar_sum f s w
      omega
    unfold high at q
    rw [same] at q
    have := bar_sum f s w
    exact rises (by omega) (Nat.le_refl _) q
  unfold hits
  rw [count_together,count_together]
  omega

def third := high (together prime)

theorem third_note (x : Nat) : third x = prime (count (count x)) := by
  unfold third high
  rw [count_together,primetally]

theorem rank_eleven (n : Nat) (p : prime n = true) (k : count n = 11) : n = 31 := by
  have l : 31 ≤ n := by
    by_cases a : n ≤ 30
    · have := monotone a
      have b : count 30 = 10 := by decide
      omega
    · omega
  have u : n < 37 := by
    by_cases a : 37 ≤ n
    · have := monotone a
      have b : count 37 = 12 := by decide
      omega
    · omega
  have : n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 := by omega
  rcases this with h|h|h|h|h|h <;> subst n <;> first | rfl | revert p; decide

/-- The two-hit exception one level higher would place consecutive bar
starts at 11 and 31, but a width of 20 contradicts the low-track obstruction. -/
theorem no_upper_exception {s w : Nat}
    (lo : triple prime s w) (hi : triple (high prime) s w)
    (pos : 0 < hits prime s w) (sound : heard (high prime) s w)
    (h : tally (together prime) s = 2 ∧ hits (together prime) s w = 2 ∧
         together prime s = true) : False := by
  obtain ⟨start,d,ps⟩ := h
  have wide := width_six lo hi pos sound
  have hw : 0 < w := by obtain ⟨i,l,u,_⟩ := sound; omega
  have pt := (preserve lo hi s (by omega) (by omega)).trans ps
  have atS : count (count s) = 3 := by
    rw [← primetally s, ← count_together, tick, ps, start]
    rfl
  have atT : count (count (s+w)) = 5 := by
    rw [← primetally (s+w), ← count_together, tick, pt, bar_sum, start, d]
    rfl
  simp only [together, Bool.and_eq_true, count_track] at ps pt
  have h₁ := rank_five s ps.1 (only_five _ ps.2 atS)
  have h₂ := rank_eleven (s+w) pt.1 (rank_five _ pt.2 atT)
  omega

/-- With three audible tracks, the width, the low hits and the simultaneous
low and middle hits must all be positive multiples of six. -/
theorem three_tracks {s w : Nat}
    (lo : triple prime s w) (hi : triple (high prime) s w) (top : triple third s w)
    (a : heard prime s w) (b : heard (high prime) s w) (c : heard third s w) :
    w % 6 = 0 ∧ hits prime s w % 6 = 0 ∧ hits (together prime) s w % 6 = 0 ∧
    0 < hits (together prime) s w := by
  have pos := hit_iff.mpr a
  have joint := joint_hit lo hi pos b
  refine ⟨width_six lo hi pos b, ?_, ?_, joint⟩
  · rcases six_or_original lo hi pos b with h|⟨rfl,rfl,_⟩
    · exact h
    · have h := top 11 (by decide) (by decide)
      exact False.elim ((by decide : third (11+6) ≠ third 11) h)
  · rcases any_track (preserve lo hi) top joint c with h|h
    · exact h
    · exact False.elim (no_upper_exception lo hi pos b h)

/-- Depth zero tests the number. At each further depth first take another
inclusive prime count. This is not the count of beats of the previous track. -/
def voice : Nat → Track
  | 0 => prime
  | d+1 => fun x => voice d (count x)

theorem second_eq : voice 1 = high prime := by
  funext n
  exact (count_track n).symm

theorem third_eq : voice 2 = third := by
  funext n
  exact (third_note n).symm

/-- Exact first disagreement with the beat one bar earlier, with no
reference to a position before the selected beginning. -/
def breaks (f : Track) (s w k : Nat) : Prop :=
  (∀ i : Fin k, f (s+w+i.val) = f (s+i.val)) ∧ f (s+w+k) ≠ f (s+k)

theorem four_breaks :
    breaks (voice 0) 5 6 14 ∧ breaks (voice 1) 5 6 12 ∧
    breaks (voice 2) 5 6 6 ∧ breaks (voice 3) 5 6 0 := by
  unfold breaks
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem reversed :
    breaks (voice 0) 350 14 15 ∧ breaks (voice 1) 350 14 17 := by
  unfold breaks
  decide +kernel

-- Removing the audible-high hypothesis permits a one-hit bar.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem silent_control :
    triple prime 251 6 ∧ triple (high prime) 251 6 ∧
    hits prime 251 6 = 1 ∧ ¬ heard (high prime) 251 6 := by
  have replay : ∀ i : Fin 12,
      prime (251+i.val+6) = prime (251+i.val) ∧
      high prime (251+i.val+6) = high prime (251+i.val) ∧
      high prime (251+i.val) = false := by decide +kernel
  have eq (x : Nat) (a : 251 ≤ x) (b : x < 251+2*6) :
      prime (x+6) = prime x ∧ high prime (x+6) = high prime x ∧ high prime x = false := by
    have q := replay ⟨x-251,by omega⟩
    simp only [show 251+(x-251)=x by omega] at q
    exact q
  refine ⟨fun x l u => (eq x l u).1, fun x l u => (eq x l u).2.1, ?_, ?_⟩
  · decide +kernel
  · rintro ⟨x,l,u,p⟩
    exact Bool.noConfusion (p.symm.trans (eq x l (by omega)).2.2)

/-- Multiples of six alone are not enough. The bar beginning at 48 has six
low notes, with both tracks audible, but 59 is prime and 59+60 is not. -/
theorem multiples_insufficient :
    hits prime 48 30 = 6 ∧ heard (high prime) 48 30 ∧ ¬ triple prime 48 30 := by
  refine ⟨by decide +kernel, ⟨59,by decide,by decide,by decide +kernel⟩, ?_⟩
  intro h
  have a := h 59 (by decide) (by decide)
  have b := h (59+30) (by decide) (by decide)
  exact (by decide +kernel : prime (59+30+30) ≠ prime 59) (b.trans a)

/-- Six consecutive integers past 3 have at most two prime positions. -/
theorem six_density (t : Nat) (ht : 3 ≤ t) : count (t+6) ≤ count t + 2 := by
  let inc (x : Nat) := if prime x then 1 else 0
  have bound (x : Nat) : inc x ≤ 1 := by unfold inc; split <;> omega
  have zero (x : Nat) (hx : t < x) (blocked : x % 2 = 0 ∨ x % 3 = 0) : inc x = 0 := by
    unfold inc
    split
    next h =>
      have := odd_prime x h
      have := (mod_three x h).2
      omega
    next => rfl
  have pair (x : Nat) (hx : t < x) : inc x + inc (x+1) ≤ 1 := by
    have a := bound x
    have b := bound (x+1)
    by_cases h : x % 2 = 0
    · have := zero x hx (.inl h)
      omega
    · have := zero (x+1) (by omega) (.inl (by omega))
      omega
  have a := pair (t+1) (by omega)
  have b := pair (t+3) (by omega)
  have c := pair (t+5) (by omega)
  have blocked : ∀ x, t < x → x % 6 = 2 ∨ x % 6 = 3 →
      inc x + inc (x+1) = 0 := by
    intro x l rem
    have u := zero x l (by omega)
    have v := zero (x+1) (by omega) (by omega)
    omega
  have someRest : inc (t+1)+inc (t+2) = 0 ∨
      inc (t+3)+inc (t+4) = 0 ∨ inc (t+5)+inc (t+6) = 0 := by
    by_cases p : (t+1)%6 = 2 ∨ (t+1)%6 = 3
    · exact .inl (blocked (t+1) (by omega) p)
    by_cases q : (t+3)%6 = 2 ∨ (t+3)%6 = 3
    · exact .inr (.inl (blocked (t+3) (by omega) q))
    · exact .inr (.inr (blocked (t+5) (by omega) (by omega)))
  have add (n : Nat) : count (n+1) = count n + inc (n+1) := rfl
  simp only [add]
  change inc (t+1)+inc (t+2) ≤ 1 at a
  change inc (t+3)+inc (t+4) ≤ 1 at b
  change inc (t+5)+inc (t+6) ≤ 1 at c
  change count t + inc (t+1) + inc (t+2) + inc (t+3) + inc (t+4) +
    inc (t+5) + inc (t+6) ≤ count t + 2
  omega

theorem density (t w : Nat) (ht : 3 ≤ t) (hw : w % 6 = 0) :
    3 * (count (t+w) - count t) ≤ w := by
  have step : ∀ n : Nat, count (t+6*n) ≤ count t + 2*n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have a := six_density (t+6*n) (by omega)
      rw [show t+6*(n+1) = t+6*n+6 by omega]
      omega
  have a := step (w/6)
  rw [show 6*(w/6) = w by omega] at a
  omega

def stack (voices s w : Nat) : Prop :=
  ∀ d, d < voices → triple (voice d) s w ∧ heard (voice d) s w

/-- Remove the integer track by retaining one position per prime. All other
tracks still repeat at their new width. A carried first note counts only
after checking that its shifted copy lies among the retained ranks. -/
theorem compress {n s w : Nat} (h : stack (n+1) s w) :
    stack n (tally prime s + 1) (hits prime s w) := by
  obtain ⟨lo, loud⟩ := h 0 (by omega)
  change triple prime s w at lo
  have pos : 0 < hits prime s w := hit_iff.mpr loud
  have once := bar_sum prime s w
  have twice := shift lo (show s ≤ s+w by omega) (by omega)
  have offset (x : Nat) (l : s ≤ x) (u : x < s+2*w) :
      count (x+w) = count x + hits prime s w := by
    rw [← primetally, ← primetally, show x+w+1 = x+1+w by omega]
    exact shift lo (by omega) (by omega)
  intro d hd
  obtain ⟨e, v⟩ := h (d+1) (by omega)
  constructor
  · intro k l u
    obtain ⟨x,xl,xu,xk⟩ := reaches prime
      (show tally prime s < k by omega) (show k ≤ tally prime (s+w+w) by omega)
    rw [primetally] at xk
    have t := e x xl (by omega)
    change voice d (count (x+w)) = voice d (count x) at t
    rw [offset x xl (by omega), xk] at t
    exact t
  · obtain ⟨x,l,u,p⟩ := v
    have b := ordered prime (show s ≤ x+1 by omega)
    have c := ordered prime (show x+1 ≤ s+w by omega)
    rw [primetally] at b c
    by_cases eq : count x = tally prime s
    · have q := (e x l (by omega)).trans p
      change voice d (count (x+w)) = true at q
      exact ⟨count (x+w), by rw [offset x l (by omega)]; omega,
             by rw [offset x l (by omega)]; omega, q⟩
    · exact ⟨count x, by omega, by omega, p⟩

theorem geometry {n s w : Nat} (h : stack (n+2) s w) :
    4 ≤ s ∧ w % 6 = 0 ∧ 3 * hits prime s w ≤ w := by
  obtain ⟨lo,first⟩ := h 0 (by omega)
  obtain ⟨hi,second⟩ := h 1 (by omega)
  rw [second_eq] at hi second
  change triple prime s w at lo
  have pos : 0 < hits prime s w := hit_iff.mpr first
  have mult := width_six lo hi pos second
  obtain ⟨x,l,u,_⟩ := second
  have big : 6 ≤ w := by omega
  have left : 4 ≤ s := by
    by_cases a : s ≤ 3
    · have p := (lo 3 a (by omega)).trans (by decide : prime 3 = true)
      have b := (mod_three _ p).2
      omega
    · omega
  refine ⟨left,mult,?_⟩
  have bound := density (s-1) w (by omega) mult
  unfold hits
  rw [show s+w = s-1+w+1 by omega, primetally, show s = s-1+1 by omega, primetally]
  exact bound

theorem three_minimum {s w : Nat} (h : stack 3 s w) : 54 ≤ w := by
  have a := (geometry (n:=1) h).2.2
  have b := (geometry (n:=0) (compress h)).2.2
  obtain ⟨l,hl⟩ := h 0 (by decide)
  obtain ⟨m,hm⟩ := h 1 (by decide)
  obtain ⟨t,ht⟩ := h 2 (by decide)
  rw [second_eq] at m hm
  rw [third_eq] at t ht
  have top := three_tracks l m t hl hm ht
  have eq : hits prime (tally prime s+1) (hits prime s w) = hits (together prime) s w := by
    unfold hits
    rw [show tally prime s + 1 + (tally prime (s+w)-tally prime s) =
          tally prime (s+w) + 1 by have := ordered prime (show s ≤ s+w by omega); omega,
        primetally, primetally, count_together, count_together]
  rw [eq] at b
  omega

/-- For any number of audible tracks from three up, each extra track
multiplies this necessary lower bound on the common period by three. -/
theorem stack_cost (k : Nat) {s w : Nat} (h : stack (k+3) s w) :
    54 * 3^k ≤ w := by
  induction k generalizing s w with
  | zero => simpa using (three_minimum h)
  | succ k ih =>
    have lower := ih (compress (n:=k+3) h)
    have bound := (geometry (n:=k+2) h).2.2
    rw [Nat.pow_succ]
    omega

end PrimeRhythm

#print axioms PrimeRhythm.any_track
#print axioms PrimeRhythm.light_iff
#print axioms PrimeRhythm.three_tracks
#print axioms PrimeRhythm.compress
#print axioms PrimeRhythm.stack_cost
#print axioms PrimeRhythm.four_breaks
#print axioms PrimeRhythm.reversed
