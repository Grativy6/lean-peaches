import OverlapMask

namespace ExtraRun
open Window.K Window.Turn Window.Warning Window.Warning.Lift

theorem exponent_charge {n b u : ℕ} (h : Later n) (e : ways n 16=2^b) (low : n<2^u) :
    b+44<16*u := by
  have cap := (power_window h.1 h.2).2.trans (upper_power low (beyond h.1 h.2).2)
  rw [at_center,e,Nat.cast_pow,Nat.cast_ofNat] at cap
  have paid := (mul_le_mul_of_nonneg_right
    (by decide +kernel : (2:ℤ)^60≤Window.Turn.norm 16) (by positivity : (0:ℤ)≤2^b)).trans_lt cap
  rw [←pow_add] at paid
  have := (pow_lt_pow_iff_right₀ (by decide : (1:ℤ)<2)).mp paid
  omega

theorem align {n s j i : ℕ} (later : Later n) (power : ways n 16=2^(j+2*s))
    (small : j<2) (meet : s+64=precision 28+i) :
    Agrees (word (branch 4 n)) (tail j) 18 i := by
  have atRow := residue later power
  rw [two_streams,meet] at atRow
  have view := drop_bits j (precision 28) i
  intro t tiny hi
  rw [←atRow,←last small,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,
      decide_eq_true hi,decide_eq_true tiny,Bool.true_and,Bool.true_and,←view,
      Nat.testBit_div_two_pow,Nat.add_comm t i]

def length := 33555469

/-- Price of this comparison, with the entire earlier 64-bit region
    already excluded. An accepted alignment has no existence content. -/
def settled (u : ℕ) := ∀ (s j i : ℕ) (r : Fin 16), j<2 →
    s+64=precision 28+i → j+2*s+44<16*u → ¬Agrees (word r) (tail j) 18 i

theorem precise (u : ℕ) : settled u ↔ u≤length := by
  have old : precision 28=268435520 := depth_paid.2.2
  unfold length
  constructor
  · intro ok
    by_contra! next
    exact ok 268443734 0 8278 14 (by decide) (by omega) (by omega) (first _)
  · intro cheap s j i r small date cap
    exact cleared j small r i (by omega)

theorem extend {u n : ℕ} (ok : settled u) (short : n.log2<u) :
    Extra n 16 ↔ n=33 := by
  refine ⟨fun hit => ?_,fun e => e.symm ▸ halfway 16⟩
  by_contra diff
  have later : Later n := ⟨hit,diff⟩
  obtain ⟨live,b,paid⟩ := (power_iff n 16).mp hit
  have size := exponent_charge later paid ((Nat.log2_lt (by omega : n≠0)).mp short)
  obtain ⟨j,s,tiny,e⟩ : ∃ j s : ℕ, j<2 ∧ b=j+2*s :=
    ⟨b%2,b/2,by omega,by omega⟩
  rw [e] at paid size
  by_cases high : s+64≤precision 28
  · have failure := single_stream later paid high
    interval_cases j
    · exact failure two_words.1
    · exact failure two_words.2
  obtain ⟨i,eq⟩ := Nat.exists_eq_add_of_le (show precision 28≤s+64 by omega)
  exact ok s j i _ tiny eq size (align later paid tiny eq)

theorem result (n : ℕ) (short : n.log2<33555469) :
    width (size n 16 true)=width (size n 16 false)+1 ↔ n=33 :=
  extend ((precise length).mpr le_rfl) short

end ExtraRun
