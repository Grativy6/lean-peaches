import AllWidths

namespace MoreRoom
open RoomFor54 PrimeRhythm SixBeats

/-- At most one flag per 10-bit lane, with all lanes after w empty. -/
def sparse (w x : Nat) := ∀ i, digit x i ≤ if i < w then 1 else 0

theorem seed (w : Nat) : sparse w (stripe 10 w) := by
  intro i
  have := repeated_digit 1 w i (by decide)
  rw [Nat.one_mul] at this
  exact Nat.le_of_eq this

theorem thinner {w x : Nat} (s : sparse w x) (m : Nat) : sparse w (x &&& m) := by
  intro i
  rw [and_digit]
  exact Nat.le_trans Nat.and_le_left (s i)

def mass (x : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => mass x k + digit x k

theorem head_lane (x w : Nat) :
    mass x (w+1) = mass (x/1024) w + x%1024 := by
  induction w with
  | zero => simp [mass,d0]
  | succ j ih =>
    change mass x (j+1) + digit x (j+1) = mass (x/1024) j + digit (x/1024) j + x%1024
    rw [ih, ds]
    omega

/-- In base 1024, each power of the base is 1 modulo 1023. The sum of the
digits is smaller than 1023, so the remainder is the exact population. -/
theorem population {w x : Nat} (s : sparse w x) (small : w < 1023) :
    x%1023 = mass x w ∧ mass x w ≤ w := by
  induction w generalizing x with
  | zero =>
    have z : x = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have g := s (i/10)
      simp only [Nat.not_lt_zero, ↓reduceIte, Nat.le_zero] at g
      have b := digit_bit x (i/10) (i%10) (by omega)
      rw [show 10*(i/10)+i%10=i by omega, g] at b
      simp [← b]
    simp [z,mass]
  | succ w ih =>
    have lower : sparse w (x/1024) := by
      intro i
      rw [← ds]
      simpa only [Nat.succ_lt_succ_iff] using s (i+1)
    obtain ⟨eq,le⟩ := ih lower (by omega)
    have unit := s 0
    simp [d0] at unit
    rw [head_lane]
    have decomp : x = mass (x/1024) w + x%1024 + 1023*(x/1024+(x/1024)/1023) := by omega
    constructor
    · conv => lhs; rw [decomp]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · omega

/-- First low note, allowing a nonempty leading rest. -/
theorem first_hit {s t : Nat} (p : tally prime s < tally prime t) :
    ∃ x, s ≤ x ∧ x < t ∧ prime x = true ∧ tally prime x = tally prime s := by
  induction t with
  | zero => simp [tally] at p
  | succ t ih =>
    by_cases h : tally prime s < tally prime t
    · obtain ⟨x,l,u,q,e⟩ := ih h
      exact ⟨x,l,by omega,q,e⟩
    have a : s ≤ t := by
      by_cases k : s ≤ t
      · exact k
      · have := ordered prime (show t+1 ≤ s by omega)
        omega
    have l := ordered prime a
    rw [tick] at p
    refine ⟨t,a,by omega,?_,by omega⟩
    cases e : prime t
    · simp [e] at p
      omega
    · rfl

/-- Each row is an overestimate. A surviving column may still be composite. -/
theorem filter_ok {q x w j : Nat} (hq : 2 ≤ q) (past : q < x) (inBar : j < w)
    (a : prime (x+j) = true) (b : prime (x+j+w) = true)
    (c : prime (x+j+w+w) = true) :
    (filterRow w q (x%q)).testBit (10*j) = true := by
  let f := stripe (10*q) ((3*w+q)/q+1)
  have ok (d : Nat) (p : prime (x+d) = true) :
      f.testBit (10*(x%q+d)) = false := by
    cases h : f.testBit (10*(x%q+d))
    · rfl
    · have u := stripe_only (k:=10*q) (by omega) _ _ h
      have eq := Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<10) u)
      rw [Nat.mod_add_mod] at eq
      simp only [prime,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at p
      have := p.2 q (by omega)
      omega
  rw [Nat.add_assoc] at b
  rw [show x+j+w+w=x+(j+w+w) by omega] at c
  unfold filterRow
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_or,
      Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
      stripe_at (by decide) _ _ inBar,
      show 10*(x%q)+10*j=10*(x%q+j) by omega,
      show 10*(x%q+w)+10*j=10*(x%q+(j+w)) by omega,
      show 10*(x%q+w+w)+10*j=10*(x%q+(j+w+w)) by omega,
      ok j a,ok (j+w) b,ok (j+w+w) c]
  rfl

/-- In a bar with first hit x and exclusive end t, all actual hits from x
onward still have their bits in m. No claim is made about unused bits. -/
def keeps (x t m : Nat) : Prop :=
  ∀ j : Nat, x+j < t → prime (x+j) = true → m.testBit (10*j) = true

theorem charge {m w x t : Nat} (u : t ≤ x+w) (p : x < t)
    (kept : keeps x t m) : tally prime t ≤ tally prime x + mass m w := by
  have grow (n : Nat) : tally prime (min (x+n) t) ≤ tally prime x + mass m n := by
    induction n with
    | zero => simp [mass,Nat.min_eq_left (Nat.le_of_lt p)]
    | succ n ih =>
      rw [mass]
      by_cases on : x+n < t
      · rw [Nat.min_eq_left (by omega)] at ih
        rw [Nat.min_eq_left (by omega), show x+(n+1) = x+n+1 by omega,tick]
        cases q : prime (x+n) with
        | true =>
          have d := kept n on q
          have b : (digit m n).testBit 0 = true := by rw [digit_bit _ _ _ (by decide),Nat.add_zero,d]
          rw [Nat.testBit_zero,decide_eq_true_eq] at b
          simp only [↓reduceIte]
          omega
        | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
      · rw [Nat.min_eq_right (by omega)] at ih
        rw [Nat.min_eq_right (by omega)]
        omega
  have a := grow w
  rw [Nat.min_eq_right u] at a
  exact a

theorem intersect {x t a b : Nat} (k : keeps x t a) (l : keeps x t b) :
    keeps x t (a &&& b) := by
  intro j h p
  rw [Nat.testBit_and,k j h p,l j h p]
  rfl

theorem first_bit {x t m : Nat} (u : x < t) (p : prime x = true)
    (k : keeps x t m) : (m % 2 == 1) = true := by
  have a := k 0 u p
  simpa [Nat.testBit_zero] using a

theorem shrink {x w m t : Nat}
    (u : x < t) (endW : t ≤ x+w) (size : w < 1023)
    (rows : List (List Nat))
    (ok : ∀ row ∈ rows, ∃ v ∈ row, keeps x t v)
    (sp : sparse w m) (valid : keeps x t m)
    (rule : cut rows m = true) :
    tally prime t ≤ tally prime x + 41 := by
  induction rows generalizing m with
  | nil =>
    rw [cut,Nat.ble_eq] at rule
    have bound := (population sp size).1
    have price := charge endW u valid
    change m%1023 ≤ 41 at rule
    omega
  | cons head tail ih =>
    rw [cut,Bool.or_eq_true, Nat.ble_eq] at rule
    rcases rule with a|b
    · have bound := (population sp size).1
      have price := charge endW u valid
      change m%1023 ≤ 41 at a
      omega
    obtain ⟨v,hv,good⟩ := ok head (by simp)
    exact ih (fun r hr => ok r (List.mem_cons_of_mem _ hr))
      (thinner sp v) (intersect valid good) (List.all_eq_true.mp b v hv)

theorem row_sound {s w x : Nat} (lo : s ≤ x)
    (q : Nat) (hq : 2 ≤ q) (past : q < x) (loop : triple prime s w) :
    keeps x (s+w) (filterRow w q (x%q)) := by
  intro j endJ p
  have second := (loop (x+j) (by omega) (by omega)).trans p
  have third := (loop (x+j+w) (by omega) (by omega)).trans second
  exact filter_ok hq past (by omega) p second third

theorem base_sound {s w x : Nat} (lo : s ≤ x)
    (past : 41 < x) (loop : triple prime s w) :
    keeps x (s+w) (firstMask w (x%210)) ∧ sparse w (firstMask w (x%210)) := by
  have row (q : Nat) (hq : 2 ≤ q) (small : q ≤ 7) (d : q ∣ 210) :
      keeps x (s+w) (filterRow w q (x%210%q)) := by
    rw [Nat.mod_mod_of_dvd _ d]
    exact row_sound lo q hq (by omega) loop
  have full : keeps x (s+w) (stripe 10 w) := by
    intro j h _
    exact stripe_at (by decide) _ _ (by omega)
  unfold firstMask
  exact ⟨intersect (intersect (intersect (intersect full
    (row 2 (by decide) (by decide) (by decide)))
    (row 3 (by decide) (by decide) (by decide)))
    (row 5 (by decide) (by decide) (by decide)))
    (row 7 (by decide) (by decide) (by decide)),
    thinner (thinner (thinner (thinner (seed w) _) _) _) _⟩

def early : List Nat := [41,43,47,53,59,61,67]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem small_starts : ∀ i : Fin 35,
    (early.all (fun x => prime (x + (420+6*i.val)))) = false := by
  decide +kernel

theorem past_table {s w : Nat} (lo : 420 ≤ w) (hi : w < 630) (six : w % 6 = 0)
    (loop : triple prime s w) : 41 < s := by
  by_cases small : s ≤ 41
  · have cut := small_starts ⟨w / 6 - 70, by omega⟩
    have eq : 420 + 6*(w/6-70) = w := by omega
    simp only [eq] at cut
    have yes : (early.all (fun x => prime (x + w))) = true := by
      rw [List.all_eq_true]
      intro x hx
      have bounds : ∀ t ∈ early, 41 ≤ t ∧ t ≤ 67 ∧ prime t = true := by
        unfold early
        decide
      obtain ⟨a,b,c⟩ := bounds x hx
      exact (loop x (by omega) (by omega)).trans c
    simp [yes] at cut
  · omega

/-- Any low-track triple in the indicated range contains at most 41 hits
per bar. Congruences are on the first hit, not necessarily on the first beat. -/
theorem upper41 {s w : Nat} (lo : 420 ≤ w) (hi : w < 630) (six : w % 6 = 0)
    (loop : triple prime s w) : hits prime s w ≤ 41 := by
  have start := past_table lo hi six loop
  by_cases empty : tally prime (s+w) ≤ tally prime s
  · unfold hits; omega
  obtain ⟨x,l,u,p,before⟩ := first_hit (show tally prime s < tally prime (s+w) by omega)
  obtain ⟨v,sp⟩ := base_sound l (by omega) loop
  have table := all_widths lo hi six
  rw [checkSlice,List.all_eq_true] at table
  have ok := table (x%210) (by
    rw [List.mem_range']
    exact ⟨x%210, by omega, by omega⟩)
  simp only [tested,first_bit u p v, ↓reduceIte] at ok
  have covers : ∀ row ∈ tailPrimes.map (choices w), ∃ t ∈ row, keeps x (s+w) t := by
    intro row hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    have bound : ∀ q ∈ tailPrimes, 2 ≤ q ∧ q ≤ 41 := by unfold tailPrimes; decide
    obtain ⟨a,b⟩ := bound q hq
    have k := row_sound l q a (by omega) loop
    refine ⟨_, ?_, k⟩
    rw [choices, List.mem_filter]
    exact ⟨List.mem_map.mpr ⟨x%q,List.mem_range.mpr (Nat.mod_lt _ (by omega)),rfl⟩,
           first_bit u p k⟩
  have bound := shrink u (by omega) (by omega) _ covers sp v ok
  unfold hits
  omega

theorem three_need_630 {s w : Nat} (h : stack 3 s w) : 630 ≤ w := by
  have width := three_need_420 h
  have many := low_hits h
  have six := (geometry (n:=1) h).2.1
  by_cases big : 630 ≤ w
  · exact big
  have few := upper41 width (by omega) six (h 0 (by decide)).1
  omega

theorem no_420 (s : Nat) : ¬ stack 3 s 420 := by
  intro h
  have := three_need_630 h
  omega

theorem more_voices_630 (k : Nat) {s w : Nat} (h : stack (k+3) s w) :
    630 * 3^k ≤ w := by
  induction k generalizing s w with
  | zero => simpa using (three_need_630 h)
  | succ k ih =>
    have small := ih (compress (n:=k+3) h)
    have bound := (geometry (n:=k+2) h).2.2
    rw [Nat.pow_succ]
    omega

end MoreRoom
#print axioms MoreRoom.upper41
#print axioms MoreRoom.three_need_630
#print axioms MoreRoom.no_420
#print axioms MoreRoom.more_voices_630
