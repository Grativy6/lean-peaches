import PickTransfer

noncomputable section
namespace Stripes.Lifted
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling

variable {A a n b x y k l z e m q i j r C D W : ℕ} {β : ℤ}

/-- The transferable ending is listed even in a row with no
    transfer, so the exact test includes the price equality. -/
structure Row (A b : ℕ) (β : ℤ) (x C D W : ℕ) : Prop extends Choice A b β x C D W where
  short : x < 2^(W+2)
  value : 2*(D:ℤ)+β=C → High (rightValue x A D) ((C:ℤ)+2)

theorem Choice.row (c : Choice A b β x C D W) : ∃ z, Row A b β z C D W := by
  by_cases even : 2*(D:ℤ)+β=C
  · obtain ⟨y,lt,same,high⟩ := c.lift even 2
    exact ⟨_,c.copy same,lt,fun _ => high⟩
  have lt := Nat.mod_lt x (Nat.two_pow_pos W)
  exact ⟨_,c.copy (Nat.mod_mod _ _),lt.trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right W 2)),fun h => (even h).elim⟩

theorem WindowData.classify (w : WindowData A b β) :
    ∃ C D W x, Row A b β x C D W := by
  obtain ⟨_,_,_,_,c⟩ := w.choose
  exact ⟨_,_,_,c.row⟩

def sent (x C D W k : ℕ) (β : ℤ) := 2*(D:ℤ)+β=C ∧ k%2^(W+2)=x
open scoped Classical

theorem Row.payment (r : Row A b β x C D W) (word : k%2^W=x%2^W) :
    Pays k A D ↔ ¬sent x C D W k β := by
  have c := r.toChoice.copy word
  by_cases exact : 2*(D:ℤ)+β=C
  · have high := r.value exact
    have test : High (rightValue k A D) ((C:ℤ)+2) ↔ k%2^(W+2)=x := by
      have eq := r.toChoice.next word
      rw [Nat.mod_eq_of_lt r.short] at eq
      rw [← eq]
      exact ⟨fun h => h.sub high,fun h => by simpa using h.add high⟩
    rw [(c.evaluation exact).2,test,sent,and_iff_right exact]
  have strict := lt_of_le_of_ne c.prices.2.1 exact
  exact iff_of_true (c.automatic strict) (fun h => exact h.1)

theorem Row.rule (r : Row A b β x C D W) (word : k%2^W=x%2^W) :
    loss (cleared k) A D=(if sent x C D W k β then 0 else 2) ∧
    (symbol k (A+2^D) (D+1)=3 ↔ sent x C D W k β) := by
  have h := (r.toChoice.copy word).hit
  have pair := fork (by have := r.toChoice.prices.1;omega) h
  rcases pair.2 with direct|hold
  · have no := (r.payment word).mp direct.1
    have right := pair.1.mp direct.1
    rw [direct.2,ite_eq_right no]
    exact ⟨rfl,iff_of_false (by omega) no⟩
  have yes := not_not.mp (mt (r.payment word).mpr hold.1)
  rw [hold.2.2,ite_eq_left yes]
  exact ⟨rfl,iff_of_true hold.2.1 yes⟩

theorem Row.loss_iff (r : Row A b β x C D W) (parity : k%2=b%2)
    (lo : A < 2^q) (cap : symbol k A q ≤ 2) :
    loss (cleared k) A q=
      if q=D ∧ k%2^W=x%2^W ∧ ¬sent x C D W k β then 2 else 0 := by
  by_cases seed : Seed k A q
  · obtain ⟨rfl,rem⟩ := (r.toChoice.seeds parity).mp seed
    rw [(r.rule rem).1]
    by_cases holds : sent x C q W k β <;> simp [rem,holds]
  have no := mt (r.toChoice.seeds parity).mpr seed
  have mature := Reentry.mature (by have := r.data.high;omega) lo
  rw [(last_two le_rfl lo mature cap seed).2.2,ite_eq_right (by tauto)]

theorem Row.missing (r : Row A b β x C D W) (word : k%2^W=x%2^W)
    (apart : ¬sent x C D W k β) : (Window.Roots.places k).card+2 ≤ k := by
  have pay := (r.rule word).1
  rw [ite_eq_right apart,cleared_loss] at pay
  exact places_of_gap (pay ▸ loss_le (segment k k) r.toChoice.hit.1)

/-- The next bit opposite to the possible transfer always gives
    an entire losing progression. -/
theorem Row.progression (r : Row A b β x C D W) :
    ∃ y < 2^(W+1), y%2^19=b ∧ ∀ k, k%2^(W+1)=y →
      loss (cleared k) A D=2 ∧ (Window.Roots.places k).card+2 ≤ k := by
  let y := x%2^W+2^W*((x/2^W+1)%2)
  have alt : y%2^W=x%2^W := by simp [y]
  have eq : y%2^19=b := (Deep.trim (by have := r.toChoice.prices;omega) alt).trans r.same
  have small := Nat.mod_lt x (Nat.two_pow_pos W)
  have bit := Nat.mod_lt (x/2^W+1) (by decide : 0 < 2)
  have lim := Nat.mul_le_mul_left (2^W) (show (x/2^W+1)%2 ≤ 1 by omega)
  have neq : y≠x%2^(W+1) := by
    rw [pow_succ,Nat.mod_mul]
    intro h
    have := Nat.mul_left_cancel (Nat.two_pow_pos W) (Nat.add_left_cancel h)
    omega
  refine ⟨y,by rw [pow_succ];unfold y;rw [mul_one] at lim;omega,eq,fun k hk => ?_⟩
  have same : k%2^W=x%2^W := by
    rw [← Nat.mod_mod_of_dvd k (pow_dvd_pow 2 (Nat.le_succ W)),hk,alt]
  have no : ¬sent x C D W k β := by
    intro h
    apply neq
    rw [← hk,← h.2,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : W+1 ≤ W+2))]
  exact ⟨(r.rule same).1.trans (ite_eq_right no),r.missing same no⟩

end Stripes.Lifted
