import MoreRoom

namespace ExtraRun
open Window.K Window.Turn Window.Warning Window.Warning.Lift

def saved (u : ℕ) :=
  ∀ s j : ℕ, j<2 → j+2*s+44<16*u → s+64≤precision 28

theorem clean_limit (u : ℕ) : saved u ↔ u≤33554434 := by
  have length' : precision 28=268435520 := depth_paid.2.2
  constructor
  · intro good
    by_contra! past
    have := good 268435457 0 (by omega) (by omega)
    omega
  · unfold saved
    omega

theorem quick (n u : ℕ) (cap : u≤33554434) (short : n.log2<u) : Extra n 16 ↔ n=33 := by
  refine ⟨fun hit => ?_,fun e => e.symm ▸ halfway 16⟩
  by_contra diff
  have later : Later n := ⟨hit,diff⟩
  obtain ⟨live,b,paid⟩ := (power_iff n 16).mp hit
  have size := exponent_charge later paid ((Nat.log2_lt (by omega : n≠0)).mp short)
  obtain ⟨j,s,tiny,e⟩ : ∃ j s : ℕ, j<2 ∧ b=j+2*s :=
    ⟨b%2,b/2,by omega,by omega⟩
  rw [e] at paid size
  have fail := single_stream later paid ((clean_limit _).mpr cap s j tiny size)
  interval_cases j
  · exact fail two_words.1
  · exact fail two_words.2

def front := ∀ n, Later n → 2^105≤n
def addresses :=
  ∀ n, Later n → ∃ m : ℕ, 2^105 ≤ m ∧ m < 2^8209 ∧
     (2:ℤ)^8209 ∣ (n:ℤ)-m ∧ gradient m%8192=4096 ∧
     ∃ i : Fin 16, (((2:ℤ)^64*evaluateAt m-1)%2^count).toNat=word i
def clean :=
  ∀ j : ℕ, j<2 → ∀ i : ℕ, ¬2^64 ∣ root j (precision 28)/2^i+1
def endings := ∀ j : ℕ, j<2 → root j (precision 28)%2^18=tail j

set_option exponentiation.threshold 20000

theorem evidence : front ∧ addresses ∧ clean ∧ endings := by
  refine ⟨fun n h => (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 105≤8192)).trans
    (input_beyond h),?_,?_,fun _ hi => last hi⟩
  · intro n h
    let i := branch 4 n
    obtain ⟨_,small,big,_⟩ := valid8205 i
    have known := (sixteen_next n h.1 h.2).2.2.2.2
    have eq : n ≡ seed8205 i [MOD 2^8209] :=
      known.trans (Nat.mod_eq_of_lt small).symm
    have dv := Nat.modEq_iff_dvd.mp eq.symm
    refine ⟨seed8205 i, (Nat.pow_le_pow_right (by decide) (by decide : 105≤8192)).trans big,
       small,?_,losses i,i,rfl⟩
    exact_mod_cast dv
  · intro j small i dv
    have test := marked (x:=root j (precision 28)) i (by decide : 2^6≤64) dv
    have no : ones (root j (precision 28)) 6=0 := by
      interval_cases j
      · exact two_words.1
      · exact two_words.2
    rw [no,Nat.zero_testBit] at test
    contradiction

end ExtraRun
