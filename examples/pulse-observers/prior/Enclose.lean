import Rival

/- Directed enclosures for the two real roots. No optimizer or
   floating-point calculation participates in the Lean proofs. -/
noncomputable section
namespace Enclose
open Set Ten Support Rival Gentle ExamplePrice Edges Flow

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

theorem precise :
    191590.436992 < halfGap ∧ halfGap < 191590.436993 ∧
    22415820872.865 < J ∧ J < 22415820872.867 := by
  norm_num [halfGap,J,pp,noise,kB,left,right,edge,prior,top,Travel.act,Travel.plan,
    Drain.speed,Tubes.rate,Tubes.S,Cross.splitRate,Leaky.a,Leaky.b,FirstBits.fast,FirstBits.slow,
    Ledger.bank,Rhythm.lo,Rhythm.hi]

def loW (a b : ℝ) := 576*6.96289002428*a + 24*1.99822809898*b + 0.0620173672
def hiW (a b : ℝ) := 576*6.96289002429*a + 24*1.99822809899*b + 0.0620173674

def loBill (a l u : ℝ) :=
  0.00059744197407 * (6.96289002428*cost a+1.99822809898*cost u) +
  22415820872.865 / (191590.436993-loW a l)^2

def hiBill (a l u : ℝ) :=
  0.00059744197408 * (6.96289002429*cost a+1.99822809899*cost l) +
  22415820872.867 / (191590.436992-hiW a u)^2

theorem wave_box {a b p q l u : ℝ} (hp : 0 ≤ p) (hl : 0 ≤ l)
    (ha : p ≤ a) (hb : l ≤ b) (hq : a ≤ q) (hu : b ≤ u) :
    loW p l ≤ wave a b ∧ wave a b ≤ hiW q u := by
  obtain ⟨a0,a1,d0,d1,_,_⟩ := weights
  have t₀ := tail_bounds.1.le
  have t₁ := tail_bounds.2.le
  have ap := hp.trans ha
  have bp := hl.trans hb
  have posA : 0 < A := by linarith
  have posD : 0 < D := by linarith
  unfold loW wave hiW
  constructor <;> gcongr

theorem small_wave {a b : ℝ} (hp : 0 ≤ a) (hl : 0 ≤ b) (hq : a ≤ 0.36) (hu : b ≤ 1) :
    wave a b ≤ 1500 := by
  exact (wave_box hp hl le_rfl le_rfl hq hu).2.trans (by norm_num [hiW])

theorem bill_box {a b l u : ℝ} (pa : 0 < a) (ua : a ≤ 0.36)
    (pl : 0 < l) (lb : l ≤ b) (ub : b ≤ u) (u1 : u ≤ 1) :
    loBill a l u ≤ total a b ∧ total a b ≤ hiBill a l u := by
  obtain ⟨w₁,w₂⟩ := wave_box pa.le pl.le (le_refl a) lb le_rfl ub
  have p : 0 < 191590.436992 - hiW a u := by
    unfold hiW
    linarith
  obtain ⟨p₁,p₂,j₁,j₂⟩ := precise
  have t : 0 < halfGap - wave a b := by linarith
  obtain ⟨a₁,a₂,d₁,d₂,s₁,s₂⟩ := weights
  have j := Ten.noise_pos
  have U := Ten.price_pos
  have d : 0 < D := by linarith
  have e : 0 < A := by linarith
  have g := pl.trans_le lb
  have k := g.trans_le ub
  have x := cost_nonneg a
  have y := cost_nonneg b
  have z := cost_nonneg u
  have m : cost u ≤ cost b := by
    rcases ub.eq_or_lt with eq|lt
    · rw [eq]
    exact (smaller g lt).le
  have n : cost b ≤ cost l := by
    rcases lb.eq_or_lt with eq|lt
    · rw [eq]
    exact (smaller pl lt).le
  unfold loBill total hiBill bill fee
  constructor <;> gcongr

theorem cube : ∃ t : ℝ, (2.8844991406 ≤ t ∧ t ≤ 2.8844991407) ∧ t^3 = 24 := by
  have h : Continuous (fun x : ℝ => x^3) := by fun_prop
  exact intermediate_value_Icc (by norm_num : (2.8844991406:ℝ) ≤ 2.8844991407)
    h.continuousOn (show (24:ℝ) ∈ Icc _ _ from ⟨by norm_num,by norm_num⟩)

theorem crosses {l h t : ℝ} (p : 0 < l) (lh : l ≤ h) (u : h ≤ 0.36)
    (tp : 0 < t) (tu : t*h ≤ 1)
    (leftSide : B 3 ≤ total l (t*l)) (rightSide : total h (t*h) ≤ B 3) :
    ∃ a, (l ≤ a ∧ a ≤ h) ∧ total a (t*a) = B 3 := by
  have cont : ContinuousOn (fun a => total a (t*a)) (Icc l h) := by
    intro a ha
    have ap := p.trans_le ha.1
    have bp := mul_pos tp ap
    have hi := small_wave ap.le bp.le (ha.2.trans u)
      ((mul_le_mul_of_nonneg_left ha.2 tp.le).trans tu)
    have pos : 0 < halfGap-wave a (t*a) := by linarith [heat_bounds.1]
    apply ContinuousAt.continuousWithinAt
    unfold total fee bill cost wave
    unfold wave at pos
    fun_prop (disch := positivity)
  exact intermediate_value_Icc' lh cont (show B 3 ∈ Icc _ _ from ⟨rightSide,leftSide⟩)

theorem roots {t : ℝ} (lt : 2.8844991406 ≤ t) (ut : t ≤ 2.8844991407) :
    ∃ a, (0.29880046 ≤ a ∧ a ≤ 0.29880047) ∧ total a (t*a) = B 3 := by
  apply crosses (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
  · have q := bill_box (a:=0.29880046) (b:=t*0.29880046)
      (l:=2.8844991406*0.29880046) (u:=2.8844991407*0.29880046)
      (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith) (by norm_num)
    exact base_bounds.2.1.le.trans (le_trans (by norm_num [loBill,loW,cost]) q.1)
  · have q := bill_box (a:=0.29880047) (b:=t*0.29880047)
      (l:=2.8844991406*0.29880047) (u:=2.8844991407*0.29880047)
      (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith) (by norm_num)
    exact q.2.trans (le_trans (by norm_num [hiBill,hiW,cost]) base_bounds.1.le)

theorem equal_root :
    ∃ a, (0.35148377 ≤ a ∧ a ≤ 0.35148379) ∧ total a a = B 3 := by
  have low : B 3 ≤ total 0.35148377 (1*0.35148377) := by
    rw [one_mul]
    have q := bill_box (a:=0.35148377) (b:=0.35148377)
      (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num)
    exact base_bounds.2.1.le.trans (le_trans (by norm_num [loBill,loW,cost]) q.1)
  have high : total 0.35148379 (1*0.35148379) ≤ B 3 := by
    rw [one_mul]
    have q := bill_box (a:=0.35148379) (b:=0.35148379)
      (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num)
    exact q.2.trans (le_trans (by norm_num [hiBill,hiW,cost]) base_bounds.1.le)
  simpa only [one_mul] using crosses (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) low high

end Enclose
