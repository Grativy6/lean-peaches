import DuoBit
import DuoDrift

noncomputable section
namespace Stripes.Duo
open Finset

variable {e f a b c t s : ℕ} {S T : Finset ℕ}

def widen (S : Finset ℕ) (e f : ℕ) := RunMass.before (2^f) e S

theorem widen_mem (le : e ≤ f) :
    s%2^f ∈ widen S e f ↔ s%2^e ∈ S := by
  rw [widen,RunMass.before,mem_filter,mem_range,
    and_iff_right (Nat.mod_lt _ (Nat.two_pow_pos f)),Nat.mod_mod_of_dvd _ (pow_dvd_pow _ le)]

theorem widen_size (low : ∀ i ∈ S, i<2^e) (le : e≤f) :
    (widen S e f).card=2^(f-e)*S.card := by
  rw [widen,show 2^f=2^e*2^(f-e) by rw [← pow_add,Nat.add_sub_of_le le]]
  exact RunMass.period low _

theorem widen_drift (low : ∀ i ∈ S, i<2^e) (le : e≤f)
    (small : drift S e c) : drift (widen S e f) f c := by
  intro start n
  have eq : seen (widen S e f) f start n=seen S e start n := by
    ext i
    rw [seen,seen,mem_filter,mem_filter,widen_mem le]
  have frac : ((widen S e f).card:ℝ)/2^f=(S.card:ℝ)/2^e := by
    rw [widen_size low le,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      show (2:ℝ)^f=2^(f-e)*2^e by rw [← pow_add,Nat.sub_add_cancel le]]
    exact mul_div_mul_left _ _ (by positivity)
  rw [eq,frac]
  exact small start n

theorem add_fresh (le : e ≤ f) (low : ∀ i ∈ S, i < 2^e)
    (high : ∀ i ∈ T, i < 2^f) (sub : widen S e f ⊆ T)
    (cost : (T \ widen S e f).card=b)
    (prior : drift S e a) : drift T f (a+b) := by
  have rem := basic_drift (S:=T \ widen S e f) (fun i h => high i (mem_sdiff.mp h).1)
  rw [cost] at rem
  have both := drift_sum rem (widen_drift low le prior) sdiff_disjoint
  rwa [sdiff_union_of_subset sub,add_comm b a] at both

theorem short_sub (old : 3 ≤ t) (cap : t+1 ≤ 38) :
    widen (short t) (readWidth t) (readWidth (t+1)) ⊆ short (t+1) := by
  intro s mem
  obtain ⟨low,oldMem⟩ := mem_filter.mp mem
  have part := (short_iff (by omega) (by omega)).mp oldMem
  have goal : s%2^readWidth (t+1) ∈ short (t+1) := by
    rw [short_iff (by omega) cap]
    exact ⟨part.1,stays_done part.2.1 (by decide) (by omega),
      stays_done part.2.2 (by decide) (by omega)⟩
  rwa [Nat.mod_eq_of_lt (mem_range.mp low)] at goal

theorem short_size (old : 3 ≤ t) (cap : t ≤ 38) :
    6*(short t).card+4=4^(t-2) := by
  have count := (correction old cap).2.2.2.2.2.2
  have bound := short_card (by omega) cap
  rw [clear_card] at bound
  omega

/-- At every new step exactly two new short classes suffice. -/
theorem two_new (old : 3 ≤ t) (cap : t+1 ≤ 38) :
    (short (t+1) \ widen (short t) (readWidth t) (readWidth (t+1))).card=2 := by
  have next := short_size (by omega) cap
  have prior := short_size old (by omega)
  rw [show t+1-2=t-2+1 by omega,pow_succ] at next
  have length : readWidth (t+1)=readWidth t+2 := by unfold readWidth width;omega
  rw [card_sdiff_of_subset (short_sub old cap),widen_size (fun _ h => short_small h) (by omega),
    show readWidth (t+1)-readWidth t=2 by omega]
  omega

theorem compact (old : 3 ≤ t) (cap : t ≤ 38) : drift (short t) (readWidth t) (2*(t-3)) := by
  induction t,old using Nat.le_induction with
  | base =>
    have cost := short_size (by decide : 3 ≤ 3) (by decide)
    have eq : (short 3).card=0 := by omega
    have out := basic_drift (S:=short 3) (fun _ h => short_small h)
    rwa [eq] at out
  | succ t low ih =>
    rw [show 2*(t+1-3)=2*(t-3)+2 by omega]
    exact add_fresh (by unfold readWidth width;omega) (fun _ h => short_small h)
      (fun _ h => short_small h) (short_sub low cap) (two_new low cap) (ih (by omega))

theorem all_clear (old : 3 ≤ t) (cap : t ≤ 38) : drift (clear t) (width t) (2*(t-3)) := by
  rw [← expand_short (by omega) cap]
  exact widen_drift (fun _ h => short_small h) (Nat.sub_le _ _) (compact old cap)

theorem pool_drift (old : 3 ≤ t) (cap : t≤38) :
    drift (pool t) (width t) (2*(t-3)+4) := by
  have rem : (pool t \ clear t).card=4 := by
    rw [card_sdiff_of_subset (clear_subset _),pool_card,clear_card]
    have := four_pending old cap
    have := joint_partition t
    omega
  have rest := basic_drift (S:=pool t \ clear t) (fun _ h => pool_small (mem_sdiff.mp h).1)
  rw [rem] at rest
  have both := drift_sum rest (all_clear old cap) sdiff_disjoint
  rwa [sdiff_union_of_subset (clear_subset _),add_comm 4] at both

end Stripes.Duo
