import ShortAndLong

/- Calibrations supplied in Lean to the two-language calculation.
   These are local estimates on a coefficient, before comparing any
   growth rates or deducing a last possible allowance. -/
namespace Earlier
open Window.FactorGap Window.Beyond Window.Warning Window.Center

set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def Other (k n : ℕ) := 0<k ∧ Extra n k ∧ n≠2*k+1

def Counts :=
  (∀ k n, Other k n → 20≤k → n<2^511 →
    ∃ u : ℕ, u^4≤1595^4*n ∧ k≤3*u^2+42*((n.log2+1)*(n.sqrt+1))) ∧
  (∀ k n, Other k n → 2^511≤n → 8*(n.sqrt+1)≤k →
    k≤56*((n.log2+1)*(n.sqrt+1)) ∧
      ∃ a : ℕ, n.choose k≤2^a ∧ 8*a≤19*k+56*((n.log2+1)*(n.sqrt+1))) ∧
  (∀ k n, Other k n → 2^511≤n → 8*(n.sqrt+1)≤k →
      ∃ a : ℕ, n.choose k≤2^a ∧ 200*a≤475*k+1168*((n.log2+1)*(n.sqrt+1)))

def HighCost := ∀ t k n, Other k n → desired t≤k → desired t≤n.log2+1 →
    n.sqrt+1≤chosen t*k → ∃ a : ℕ, n.choose k≤2^a ∧ 512*a≤229*((n.log2+1)*k)

theorem ordinary {k n : ℕ} (ok : Other k n) (big : 16≤k) :
    ∃ b, Later k n b := by
  have past := (after_halfway k n ok.1 ok.2.1).resolve_left ok.2.2
  obtain ⟨_,b,pay⟩ := (power_iff n k).mp ok.2.1
  exact ⟨b,Later.of_power big (by omega) pay⟩

theorem count_input : Counts := by
  constructor
  · intro k n hit big _
    obtain ⟨b,ok⟩ := ordinary hit (by omega)
    have sc := use_scale n (by have := ok.past;omega)
    obtain ⟨T,ct,tau⟩ := available n
    exact ⟨_,short_budget sc ct,sc.short ok big tau⟩
  suffices both : ∀ k n, Other k n → 2^511≤n → 8*(n.sqrt+1)≤k →
      (k≤56*((n.log2+1)*(n.sqrt+1)) ∧
        ∃ a : ℕ, n.choose k≤2^a ∧ 8*a≤19*k+56*((n.log2+1)*(n.sqrt+1))) ∧
      (∃ a : ℕ, n.choose k≤2^a ∧ 200*a≤475*k+1168*((n.log2+1)*(n.sqrt+1))) by
    exact ⟨fun k n r l w => (both k n r l w).1,fun k n r l w => (both k n r l w).2⟩
  intro k n hit long wide
  have root : 4≤n.sqrt := by by_contra! bad;rw [Nat.sqrt_lt] at bad;omega
  obtain ⟨b,ok⟩ := ordinary hit (by omega)
  have sc := use_scale n (by omega)
  have len : 512≤n.log2+1 := by
    have := (Nat.le_log2 (by omega : n≠0)).mpr long;omega
  obtain ⟨T,ct,tau⟩ := available n
  have low := pay_long sc len ct
  obtain ⟨a,e,hi,cap⟩ := sc.screen ok tau (by omega)
  exact ⟨⟨cap,a,e,hi⟩,estimate sc ok tau low len (half_room (by omega)) wide⟩

theorem calibrate {k n A P : ℕ} (hit : Other k n) (pos : 0<A) (thin : Price (density A) P)
    (w : demand A P≤k) (l : demand A P≤n.log2+1) (small : n.sqrt+1≤A*k) :
    ∃ a : ℕ, n.choose k≤2^a ∧ 512*a≤229*((n.log2+1)*k) := by
  unfold demand at w l
  have budget : Budget A (span A) P (n.log2+1) :=
    ⟨pos,by omega,span_ok _,thin,by omega,by omega⟩
  have below := Nat.le_mul_of_pos_right (128*(P+1)) (Nat.mul_pos pos pos)
  obtain ⟨b,ok⟩ := ordinary hit (by omega)
  exact budget.coefficient (use_scale n (by have := ok.past;omega)) small ok
    (by omega) (by omega) (by omega)

theorem high_input : HighCost :=
  fun t _ _ hit size width small => calibrate (A:=chosen t) (P:=ringSize (chosen t))
    hit (Nat.succ_pos _) (frame_price _).1 size width small

end Earlier
