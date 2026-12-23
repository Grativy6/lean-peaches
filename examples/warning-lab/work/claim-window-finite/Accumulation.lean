import Readout
import ShortBands
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

noncomputable section
namespace Window.FiniteHits
open Polynomial Window.K Window.Warning Window.Settling

def Endless (k : ℕ) := ∀ M : ℕ, ∃ n ≥ M, Extra n k

def tail (k M : ℕ) : Set D := {z | ∃ n ≥ M, Extra n k ∧ z=(n:D)}

def Accumulates (k : ℕ) (z : D) := ∀ M, z ∈ closure (tail k M)

theorem point {k : ℕ} (h : Endless k) : ∃ z, Accumulates k z := by
  have down (i : ℕ) : closure (tail k (i+1)) ⊆ closure (tail k i) := by
    apply closure_mono
    rintro z ⟨n,ge,hit,e⟩
    exact ⟨n,by omega,hit,e⟩
  have many (i : ℕ) : (closure (tail k i)).Nonempty := by
    obtain ⟨n,ge,hit⟩ := h i
    exact ⟨(n:D),subset_closure (show (n:D) ∈ tail k i from ⟨n,ge,hit,rfl⟩)⟩
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun i => closure (tail k i)) down many isClosed_closure.isCompact (fun _ => isClosed_closure)
  exact ⟨z,Set.mem_iInter.mp hz⟩

-- Each nonconstant integer polynomial eventually leaves every fixed interval.
theorem escapes (f : ℤ[X]) (pos : 0 < f.natDegree) (M : ℕ) :
    ∃ L : ℕ, ∀ n ≥ L, M < (f.eval (n:ℤ)).natAbs := by
  let _ := f.tendstoCofinite_of_natDegree_ne_zero pos.ne'
  have finite := Filter.TendstoCofinite.finite_preimage (fun n => f.eval n)
    (Set.finite_Icc (-(M:ℤ)) M)
  obtain ⟨l,hl⟩ := finite.bddAbove
  refine ⟨l.natAbs+1,?_⟩
  intro n hn
  by_contra! small
  have le := hl (show f.eval (n:ℤ) ∈ Set.Icc (-(M:ℤ)) M from
    ⟨by omega,by omega⟩)
  omega

-- A divisor whose absolute size outgrows the fixed odd budget must
-- acquire the requested number of twos.
theorem factor_twos {k : ℕ} (g : ℤ[X]) (factor : g ∣ cleared k)
    (deg : 0<g.natDegree) (q : ℕ) :
    ∃ L : ℕ, ∀ n ≥ L, Extra n k → (2:ℤ)^q ∣ g.eval (n:ℤ) := by
  obtain ⟨L,large⟩ := escapes g deg (k.factorial*2^q)
  refine ⟨L,?_⟩
  intro n ge hit
  obtain ⟨_,b,hb⟩ := (power_iff _ _).mp hit
  obtain ⟨h,e⟩ := factor
  have dv : g.eval (n:ℤ) ∣ (k.factorial:ℤ)*((2:ℤ)^b) := by
    have eq := cleared_at n k
    rw [hb,e,eval_mul,Nat.cast_pow,Nat.cast_ofNat] at eq
    exact ⟨_,eq.symm⟩
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at dv
  rw [←Nat.cast_ofNat (R:=ℤ) (n:=2),←Nat.cast_pow,Int.natCast_dvd]
  by_contra bad
  have miss : ¬2^(q+1) ∣ (g.eval (n:ℤ)).natAbs :=
    fun d => bad (dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ _)) d)
  have le := Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos k) (Nat.two_pow_pos q))
    (trim_twos dv miss)
  exact (large n ge).not_ge le

theorem common {k : ℕ} {z : D} (h : Accumulates k z)
    (g : ℤ[X]) (factor : g ∣ cleared k) (deg : 0<g.natDegree) : aeval z g=0 := by
  apply PadicInt.ext_of_toZModPow.mp
  intro q
  obtain ⟨L,hl⟩ := factor_twos g factor deg q
  have closed := visible (f:=fun x : D => aeval x g) g.continuous_aeval 0 q
  apply closure_minimal _ closed (h L)
  rintro _ ⟨n,ge,hit,rfl⟩
  have d := hl n ge hit
  change view q (aeval (n:D) g) = view q 0
  have eq : aeval (n:D) g = ((g.eval (n:ℤ):ℤ):D) := by
    rw [aeval_def,←eval_map]
    simp
  rw [eq,map_zero,map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact_mod_cast d

end Window.FiniteHits
