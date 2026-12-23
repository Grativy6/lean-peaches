import OddMoments

noncomputable section
namespace Stripes.Moments
open Window.Settling Window.Roots Phase Center Density Flow Frequency

variable {k a d i q A : ℕ}

def Harmful (k a i : ℕ) : Prop :=
  a < 2^i ∧ 4 ≤ i ∧ symbol k a i=3 ∧ symbol k a (i+1)=0 ∧
    symbol k (a+2^i) (i+1) ≠ 2

theorem under_cap (check : LocalChecks k)
    (safe : ∀ x n, n < horizon k → ¬Harmful k x n)
    (upto : i ≤ horizon k) (lo : a < 2^i) : symbol k a i ≤ 3 := by
  induction i generalizing a with
  | zero => exact (level_index k lo).trans (by decide)
  | succ n ih =>
    by_cases small : n < 4
    · exact (evidence check).ceiling lo (Or.inr (by omega))
    have get (x : ℕ) (h : x < 2^n) :
        symbol k x (n+1) ≤ 3 ∧ symbol k (x+2^n) (n+1) ≤ 3 := by
      have cap := ih (by omega) h
      have flow := balance k h
      have right := positive_right h (by omega) k
      have pass : symbol k x n=3 → symbol k x (n+1)=0 → symbol k (x+2^n) (n+1)=2 := by
        intro top left
        by_contra ne
        exact safe x n upto ⟨h,by omega,top,left,ne⟩
      omega
    rw [pow_succ] at lo
    by_cases l : a < 2^n
    · exact (get a l).1
    · have h := (get (a-2^n) (by omega)).2
      rwa [Nat.sub_add_cancel (by omega : 2^n ≤ a)] at h

theorem no_harm (check : LocalChecks k)
    (safe : ∀ x n, n < horizon k → ¬Harmful k x n) :
    Even (k-(places k).card) := by
  have all (n a d : ℕ) (lo : a < 2^d) (endAt : d+n ≤ horizon k) :
      Even (lost (cleared k) a d n) := by
    induction n generalizing a d with
    | zero => exact ⟨0,rfl⟩
    | succ n ih =>
      have l := ih a (d+1) (by rw [pow_succ];omega) (by omega)
      have r := ih (a+2^d) (d+1) (by rw [pow_succ];omega) (by omega)
      rw [lost]
      apply Even.add _ r
      apply Even.add _ l
      rw [Nat.even_iff]
      have flow := balance k lo
      by_cases early : d < 4
      · have := check.shallow _ _ lo (by omega)
        omega
      have cap := under_cap check safe (by omega) lo
      have pos := positive_right lo (by omega) k
      have pass : symbol k a d=3 → symbol k a (d+1)=0 →
          symbol k (a+2^d) (d+1)=2 := by
        intro t z
        by_contra ne
        exact safe a d (by omega) ⟨lo,by omega,t,z,ne⟩
      have law := loss_zero_or_two_le (cleared k) a d
      dsimp only at law
      unfold loss at *
      omega
  have eq := total_loss k
  rw [show k-(places k).card=lost (cleared k) 0 0 (horizon k) by omega]
  exact all _ _ _ (by decide) (by omega)

theorem high_address (check : LocalChecks k) (h : Harmful k a i) :
    2^72 ≤ a ∧ 1574122160956548404565 ≤ i := by
  obtain ⟨lo,past,t,l,_⟩ := h
  have high : 2^72 ≤ a := by
    by_contra! small
    by_cases low : i < 80
    · have := (check.triple _ _ lo small low t).1
      omega
    · have := (evidence check).after_end _ small (by omega : 80 ≤ i)
      omega
  refine ⟨high,?_⟩
  have bad : ¬ NoTriple k (i+1) :=
    fun safe => safe i a past (Nat.lt_succ_self _) ⟨lo,Nat.zero_le _,t.ge,l⟩
  obtain ⟨j,b,start,lt,none,event⟩ := earliest bad
  have := first_cost check start none event
  omega

/-- This conclusion uses the two input labels and arithmetic alone. -/
theorem must_be_close (h : Harmful k (A+2^q) i) (width : 72 ≤ q) :
    q < A+2*(max 1 (Nat.log 2 A)) ∧
      (65536 ≤ A → q < A-margin A (Nat.log 2 A)) := by
  have cut := Nat.lt_pow_succ_log_self (by decide : 1 < 2) A
  obtain ⟨lo,_,three,left,bad⟩ := h
  constructor
  · have tall := cut.trans_le (Nat.pow_le_pow_right (by decide)
      (Nat.succ_le_succ (le_max_right 1 (Nat.log 2 A))))
    by_contra! wide
    exact no_overlong width (le_max_left _ _) tall wide lo three left
  · intro many
    have large : 16 ≤ Nat.log 2 A :=
      Nat.le_log_of_pow_le (by decide) (by omega)
    by_contra! long
    exact bad (terminal_gap16 width large (Nat.pow_log_le_self _ (by omega))
      cut long lo three left).2.1

/-- The first troublesome split, allowing harmless transfers before it.
    LocalChecks are the three finite hypotheses of the parity study. -/
theorem odd_location (check : LocalChecks k) (odd : Odd (k-(places k).card)) :
    ∃ i A q, i < horizon k ∧ 1574122160956548404565 ≤ i ∧ 72 ≤ q ∧ A < 2^q ∧
      A+2^q ≤ k ∧ Harmful k (A+2^q) i ∧ (∀ j a, j < i → ¬ Harmful k a j) ∧
      q < A+2*max 1 (Nat.log 2 A) ∧
      (65536 ≤ A → q < A-margin A (Nat.log 2 A)) ∧
      High (moment (A+2^q) k 1) (2*(i:ℤ)-3*q) ∧
      High (moment (A+2^q) k 2) ((i:ℤ)-3*q) := by
  classical
  have ex : ∃ i, ∃ a, i < horizon k ∧ Harmful k a i := by
    by_contra! bad
    exact Nat.not_even_iff_odd.mpr odd (no_harm check (fun a i lt => bad i a lt))
  obtain ⟨a,endAt,h⟩ := Nat.find_spec ex
  have none (j x : ℕ) (low : j < Nat.find ex) : ¬ Harmful k x j :=
    fun hit => Nat.find_min ex low ⟨x,low.trans endAt,hit⟩
  obtain ⟨high,depth⟩ := high_address check h
  let q := Nat.log 2 a
  have sq : 72 ≤ q := Nat.le_log_of_pow_le (by decide) high
  have le : 2^q ≤ a := Nat.pow_log_le_self 2 (by omega)
  have upper : a < 2^(q+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at upper
  have eq : a-2^q+2^q=a := Nat.sub_add_cancel le
  have within : a ≤ k := (symbol_small (by have := h.1; rw [pow_succ];omega :
      a < 2^(Nat.find ex+1)) h.2.2.2.1).1
  have price := both_orders h.2.1 h.1 (by omega) h.2.2.1 h.2.2.2.1
  have cost := must_be_close (A:=a-2^q) (by rw [eq];exact h) sq
  refine ⟨_,a-2^q,q,endAt,depth,sq,by omega,?_,?_,none,cost.1,cost.2,?_⟩
  · rwa [eq]
  · rwa [eq]
  · rw [eq];exact price

end Stripes.Moments
