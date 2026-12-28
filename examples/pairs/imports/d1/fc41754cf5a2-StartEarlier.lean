import EntryLimit

noncomputable section
namespace Earlier
open Window.FactorGap Window.Beyond Window.Warning Window.Center Finset Filter
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

/-- Use only the simultaneous divisibilities requested in SparsePanel. -/
def frame (R : ℕ) := (Icc 1 (2^(2*R))).lcm (fun d => d)
def ringSize (A : ℕ) := frame (density A)

theorem frame_price (R : ℕ) : Price R (frame R) ∧ frame R≤wheel R := by
  have pos : 0<frame R := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun _ hd =>
    Nat.ne_of_gt (mem_Icc.mp hd).1)
  have inc : ∀ d, 1≤d → d≤2^(2*R) → d∣frame R :=
    fun _ l r => Finset.dvd_lcm (mem_Icc.mpr ⟨l,r⟩)
  have sub : Ico 1 (2^(2*R)) ⊆ (frame R).divisors :=
    fun d hd => Nat.mem_divisors.mpr ⟨inc d (mem_Ico.mp hd).1 (mem_Ico.mp hd).2.le,pos.ne'⟩
  have sum := sum_le_sum_of_subset_of_nonneg (f:=fun d => (frame R/d).totient)
    sub (fun _ _ _ => Nat.zero_le _)
  rw [Nat.sum_div_divisors,Nat.sum_totient] at sum
  have ok := (before_power _ _ inc).trans (Nat.mul_le_mul_left _ sum)
  rw [mul_assoc] at ok
  refine ⟨fun _ _ _ => sparse pos (Nat.le_of_mul_le_mul_left ok (by decide)),?_⟩
  apply Nat.le_of_dvd (Nat.factorial_pos _)
  exact Finset.lcm_dvd fun d hd => Nat.dvd_factorial (mem_Icc.mp hd).1 (mem_Icc.mp hd).2

def demand (A P : ℕ) := max (max 512 (128^3*(A*A)))
  (max (128*(P+1)*(A*A)) (2*move A*fall A))

def chosen (t : ℕ) := t.sqrt+1
def desired (t : ℕ) := demand (chosen t) (ringSize (chosen t))
def start (t : ℕ) := ticket 144 (desired t)

theorem enough_length {A P : ℕ} (pos : 0<A) : 561≤demand A P := by
  have h := Nat.mul_pos pos pos
  unfold demand;omega

theorem cheaper {A B : ℕ} (ab : A≤B) : demand A (ringSize A)≤height B := by
  have logBound : A.log2≤B.log2 := by
    by_cases z : A=0
    · subst A;exact Nat.zero_le _
    exact (Nat.le_log2 (by omega : B≠0)).mpr ((Nat.log2_self_le z).trans ab)
  have ringBound : ringSize A ≤ panel B := by
    apply (frame_price _).2.trans
    unfold panel wheel
    apply Nat.factorial_le
    apply Nat.pow_le_pow_right (by decide)
    unfold density span;omega
  have aa := Nat.mul_le_mul ab ab
  have r := Nat.mul_le_mul (Nat.mul_le_mul_left 128 (Nat.succ_le_succ ringBound)) aa
  change 128*(ringSize A + 1)*(A*A) ≤ 128*(panel B + 1)*(B*B) at r
  have f : fall A≤fall B := by unfold fall move;gcongr
  have s : 2*move A*fall A≤2*move B*fall B := by unfold move;gcongr
  unfold height demand
  omega

theorem smaller_start (t : ℕ) :
    start t ≤ 2^(height (t+1)/2+4) ∧ start t < threshold (t+1) := by
  have ab : chosen t ≤ t+1 := Nat.succ_le_succ (Nat.sqrt_le_self _)
  have narrow : desired t≤height (t+1) := cheaper ab
  have large : 561≤desired t := enough_length (Nat.succ_pos _)
  have save : start t≤2^(height (t+1)/2+4) :=
    (under large).trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact ⟨save,save.trans_lt (Nat.pow_lt_pow_right (by decide)
    (by omega : height (t+1)/2+4 < height (t+1)))⟩

variable {k n b A P t : ℕ}

theorem cross (ok : Later k n b) (pos : 0<A)
    (thin : Price (density A) P) (wide : demand A P≤k)
    (tall : demand A P≤n.log2+1) : (A*k)^2≤n := by
  have large := ok.large
  have after := ok.past
  unfold demand at wide tall
  have budget : Budget A (span A) P (n.log2+1) :=
    ⟨pos,by omega,span_ok _,thin,by omega,by omega⟩
  have below := Nat.le_mul_of_pos_right (128*(P+1)) (Nat.mul_pos pos pos)
  exact budget.cross (use_scale n (by omega)) ok (by omega) (by omega) (by omega) rfl

theorem enter (hit : Extra n k) (skip : n≠2*k+1)
    (pos : 0<A) (thin : Price (density A) P)
    (large : ticket 144 (demand A P)≤k) : (A*k)^2≤n := by
  have hi : 561 ≤ demand A P := enough_length pos
  obtain ⟨big,wide⟩ := launch hi large
  have pk : 0<k := by omega
  have past := (after_halfway k n pk hit).resolve_left skip
  obtain ⟨_,b,pay⟩ := (power_iff n k).mp hit
  have first := (alternative pk hit).resolve_left skip
  have long : 2^511≤n := by
    have sq := Nat.pow_le_pow_left big 2
    rw [←pow_mul] at sq
    norm_num at sq
    omega
  have high := (exactly (by omega : 2≤demand A P) (by decide : 0<144) k).mpr
    large n (improved pk hit skip long)
  exact cross (Later.of_power (by omega) (by omega) pay) pos thin wide high

theorem ready (t k n : ℕ) (big : start t ≤ k) (cut : n≤t*k^2) :
    Extra n k ↔ n=2*k+1 := by
  constructor
  · intro hit
    by_contra! later
    have pk : 0<k := lt_of_lt_of_le (Nat.succ_pos _) big
    have l := enter hit later (A:=chosen t) (P:=ringSize (chosen t))
      (Nat.succ_pos _) (frame_price _).1 big
    have scale : t<(chosen t)^2 := by rw [pow_two];exact Nat.lt_succ_sqrt _
    rw [mul_pow] at l
    exact cut.not_gt ((Nat.mul_lt_mul_of_pos_right scale (by positivity : 0<k^2)).trans_le l)
  · rintro rfl;exact halfway _

theorem envelope (t : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ n≤t*k^2, (Extra n k ↔ n=2*k+1) :=
  eventually_atTop.2 ⟨start t,fun k h n => ready t k n h⟩

theorem confines (t k n : ℕ) (hit : Extra n k) (skip : n≠2*k+1) (low : n≤t*k^2) :
    k < start t ∧ n≤t*(start t-1)^2 := by
  have before : k<start t := lt_of_not_ge fun h => skip ((ready t k n h low).mp hit)
  exact ⟨before,low.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : k≤start t-1) 2))⟩

end Earlier
