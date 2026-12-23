import LateCandidate
import DeepWords

noncomputable section
namespace Stripes.Reentry
open Center Density Frequency Moments Finset Run Seeds

variable {A a n p d m N k l b e y j t u q D B W : ℕ}

open Stripes.Continue Window.Settling
variable {x : ℕ}

theorem charge (A k : ℕ) : constantOrder k A=(Run.cost k A:ℤ) := by
  simp [constantOrder,Run.cost]

theorem Anchor.pay (w : Anchor A p D B W x)
    (same : k%2^B=x%2^B) (hit : Seed k A D) :
    Pays k A D ↔ ¬High (rightValue k A D) (constantOrder x A+2) := by
  have old := mature w.high w.lo
  have low : A ≤ cutoff k D := (turn_data old w.lo hit.2.2).1
  have cut : cutoff k D < 2^D := lt_of_le_of_lt (min_le_right _ _) (past_tri old)
  obtain ⟨s,unit,price⟩ := rest_layer w.lo low cut
  have atRest := of_order (unit_eval unit 1)
  rw [Nat.cast_one] at atRest
  have h : (content k A D:ℤ) = s + constantOrder x A := by
    rw [Seeds.content,price,(w.price k same).eq,charge]
    omega
  rw [Pays,← high_int,right_eq old low,mul_scale atRest,Nat.cast_add,h]
  rw [show (s:ℤ)+constantOrder x A+((2:ℕ):ℤ)-s=constantOrder x A+2 by omega]

theorem Anchor.jump (w : Anchor A p D B W x)
    (rem : b%2^W=x%2^W) (low : W ≤ e) (jump : OrderTwo e (N:ℤ)) :
    Exact (rightValue (N+b) A D-rightValue b A D) (constantOrder x A+e-W) := by
  have same := Deep.trim w.wide rem
  have cap : A ≤ b%2^B := by rw [same];exact w.inside
  have inside := cap.trans (show b%2^B ≤ b%2^W by
    rw [← Nat.mod_mod_of_dvd b (pow_dvd_pow 2 w.wide)]
    exact Nat.mod_le _ _)
  have fixed := constant_move (q:=e-W) inside (by rw [Nat.add_sub_of_le low];exact jump.lower : (2:ℤ)^(W+(e-W)) ∣ (N:ℤ))
  rw [← charge,w.constant same] at fixed
  have power : Exact ((2:ℚ)^D) D := by simpa using pow_cost D 1
  have move := power.mul (w.dom.right (mature w.high w.lo) w.lo b
    ((w.old.trans w.wide).trans low) jump)
  rw [show (D:ℤ)+((e:ℤ)+1-p)=constantOrder x A+e-W by have := w.width;omega] at move
  rw [rightValue,rightValue,add_sub_add_comm,← mul_sub,add_comm]
  exact move.add (fixed.of_le (by omega))

theorem Anchor.next (w : Anchor A p D B W x) (same : k%2^W=x%2^W) :
    High (rightValue k A D-rightValue x A D) (constantOrder x A+2) ↔
      k%2^(W+2)=x%2^(W+2) := by
  rcases le_total x k with le|le
  · exact (compare_bits (v:=constantOrder x A) (q:=2) (F:=fun k => rightValue k A D)
      same.symm le (fun _ _ low jump => w.jump rfl low jump)).trans eq_comm
  have rev := compare_bits (v:=constantOrder x A) (q:=2) (F:=fun k => rightValue k A D)
    same le (fun _ _ low jump => w.jump same low jump)
  rw [← rev]
  exact ⟨fun h => by simpa using h.neg,fun h => by simpa using h.neg⟩

theorem Anchor.digits (w : Anchor A p D B W x) (same : k%2^W=x%2^W) :
    (symbol k (A+2^D) (D+1)=3 ↔ k%2^(W+2)=x%2^(W+2)) ∧
      loss (cleared k) A D = if k%2^(W+2)=x%2^(W+2) then 0 else 2 := by
  have old := mature w.high w.lo
  have prev := fork old w.start
  have non : ¬Pays x A D := fun h => by have := prev.1.mp h;have := w.sent;omega
  have start := not_not.mp (mt (w.pay rfl w.start).mpr non)
  have hit := (w.seed (parity_of_mod (w.old.trans w.wide) same)).mpr ⟨rfl,same⟩
  have equal : High (rightValue k A D) (constantOrder x A+2) ↔ k%2^(W+2)=x%2^(W+2) := by
    rw [← w.next same]
    exact ⟨fun h => h.sub start,fun h => by simpa using h.add start⟩
  have paid := w.pay (Deep.trim w.wide same) hit
  rw [equal] at paid
  have choice := fork old hit
  rcases choice.2 with yes|no
  · have ne := paid.mp yes.1
    have := choice.1.mp yes.1
    rw [ite_eq_right ne,yes.2]
    exact ⟨iff_of_false (by omega) ne,rfl⟩
  have full := not_not.mp (mt paid.mpr no.1)
  rw [ite_eq_left full,no.2.2]
  exact ⟨iff_of_true no.2.1 full,rfl⟩

theorem Anchor.law (w : Anchor A p D B W x) (parity : k%2=x%2)
    (lo : A < 2^q) (cap : symbol k A q ≤ 2) :
    loss (cleared k) A q =
      if q=D ∧ k%2^W=x%2^W ∧ k%2^(W+2)≠x%2^(W+2) then 2 else 0 := by
  by_cases seed : Seed k A q
  · obtain ⟨rfl,rem⟩ := (w.seed parity).mp seed
    rw [(w.digits rem).2]
    by_cases exactWord : k%2^(W+2)=x%2^(W+2) <;> simp [rem,exactWord]
  have no := mt (w.seed parity).mpr seed
  rw [(last_two le_rfl lo (mature w.high lo) cap seed).2.2,ite_eq_right (by tauto)]

end Stripes.Reentry
