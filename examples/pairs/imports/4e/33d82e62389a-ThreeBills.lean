import PowerReceipt
namespace Steps
open Window.PowerGap
set_option maxRecDepth 16384
set_option exponentiation.threshold 16384
variable {k n c : Nat}

theorem before (lo : k<2^672) : scales k n := by
  intro s cost
  have h := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (cost.trans_lt lo)
  unfold atCost at h
  omega

def global (c : Nat) := ∀ k n, model k n → Outruns k n c
def middle (c : Nat) := ∀ k n, model k n → wide k n → Outruns k n c
def late (c : Nat) := ∀ k n, model k n → 2^672≤k → Outruns k n c

theorem example1 : model (2^256) (5*2^464) ∧ ¬Outruns (2^256) (5*2^464) 46 := by
  refine ⟨⟨by decide,by decide +kernel,by decide +kernel,?_,before (by decide +kernel)⟩,?_⟩
  · have h : ¬wide (2^256) (5*2^464) := by unfold wide;decide +kernel
    exact fun a => (h a).elim
  · unfold Outruns
    rw [←pow_mul,mul_left_comm,←pow_add,mul_pow,←pow_mul]
    apply not_lt.mpr
    calc
      _ ≤ 2^1280*2^((46+464)*512) :=
        Nat.mul_le_mul_right _ (by decide +kernel)
      _ = _ := by rw [←pow_add]

theorem example2 :
    model (2^513) (2^1019) ∧ wide (2^513) (2^1019) ∧ ¬Outruns (2^513) (2^1019) 8 := by
  refine ⟨⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => by decide +kernel,
    before (by decide +kernel)⟩,Or.inr (by decide +kernel),?_⟩
  unfold Outruns
  rw [←pow_mul,←pow_add,←pow_mul,Nat.pow_lt_pow_iff_right (by decide : 1<2)]
  decide

theorem example3 : model (2^672) (2^1344) ∧ ¬Outruns (2^672) (2^1344) 1 := by
  refine ⟨⟨by decide +kernel,by decide +kernel,by decide +kernel,fun _ => by decide +kernel,?_⟩,?_⟩
  · have h := admissible (k:=2^672) (s:=0) (by unfold atCost;decide +kernel)
    rwa [pow_zero,one_mul,←pow_mul] at h
  · unfold Outruns
    rw [←pow_mul,←pow_add,←pow_mul,Nat.pow_lt_pow_iff_right (by decide : 1<2)]
    decide

theorem global_price (c : Nat) : global c ↔ 47≤c := by
  constructor
  · intro h
    by_contra! small
    exact example1.2 ((h _ _ example1.1).weaker (by omega))
  · exact fun ge _ _ h => (any h).weaker ge

theorem wide_price (c : Nat) : middle c ↔ 9≤c := by
  constructor
  · intro h
    by_contra! small
    exact example2.2.2 ((h _ _ example2.1 example2.2.1).weaker (by omega))
  · exact fun ge _ _ h w => (mid h w).weaker ge

theorem high_price (c : Nat) : late c ↔ 2≤c := by
  constructor
  · intro h
    by_contra! small
    exact example3.2 ((h _ _ example3.1 le_rfl).weaker (by omega))
  · exact fun ge _ _ h big => (high h.2.2.2.2 big).weaker ge

end Steps
