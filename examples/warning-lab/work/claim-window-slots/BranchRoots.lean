import RowZeros
import Collection
noncomputable section
namespace Window.Slots
open Polynomial Window.Settling Window.FiniteHits Window.K Window.Samples Window.Rung Finset

-- A single branch gives solutions of F(n)=0 to arbitrary precision,
-- with the prescribed low input bits. Compactness retains that constraint.
theorem arbitrarily {k : ℕ} {s : Seed} (hk : 0<k) (a : Live k s) (b : ℕ) :
    ∃ n : ℕ, Fits k s n ∧ 2^b ∣ ways n k := by
  have big (j : ℕ) : j ≤ precision j := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => rw [precision_next];omega
  have d := (a.all hk b).zero
  rw [(advance k s b).2] at d
  exact ⟨_,nested k s b,dvd_trans (Nat.pow_dvd_pow _ ((big b).trans (Nat.le_add_left _ _))) d⟩

theorem branch_root {k : ℕ} {s : Seed} (hk : 0<k) (a : Live k s) :
    ∃ z : D, aeval z (cleared k)=0 ∧ view (k.log2+s.a) z = view (k.log2+s.a) s.r := by
  let p := k.log2+s.a
  let T (b : ℕ) := {z : D | view b (aeval z (cleared k)) = view b 0 ∧ view p z = view p s.r}
  have closed (b : ℕ) : IsClosed (T b) :=
    (visible (f:=fun x : D => aeval x (cleared k)) (cleared k).continuous_aeval 0 b).inter
      (visible (f:=id) continuous_id s.r p)
  have step (i : ℕ) : T (i+1) ⊆ T i := fun _ h => ⟨coarsen (Nat.le_succ i) h.1,h.2⟩
  have each (b : ℕ) : (T b).Nonempty := by
    obtain ⟨n,fit,dv⟩ := arbitrarily hk a b
    refine ⟨n,?_,?_⟩
    · rw [aeval_def,←eval_map]
      change view b ((binaryPolynomial k).eval (n:D)) = view b 0
      rw [eval_nat,cleared_at,map_zero,map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast dvd_mul_of_dvd_right dv k.factorial
    · rw [map_natCast,map_natCast,ZMod.natCast_eq_natCast_iff]
      exact fit
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T step
    each (closed 0).isCompact closed
  exact ⟨z,PadicInt.ext_of_toZModPow.mp (fun i => (Set.mem_iInter.mp hz i).1),
    (Set.mem_iInter.mp hz 0).2⟩

-- Compare the shorter of the two stated input widths. Different entries
-- must already disagree there.
def Apart (k : ℕ) (S : Finset Seed) : Prop :=
  ∀ a∈S, ∀ b∈S, a.r % 2^(k.log2+min a.a b.a) = b.r % 2^(k.log2+min a.a b.a) → a=b

theorem roots_of_seeds {k : ℕ} (hk : 0<k) (S : Finset Seed)
    (ok : ∀ s∈S, Live k s) (away : Apart k S) :
    ∃ roots : Finset D, roots.card=S.card ∧ Zeros (cleared k) roots := by
  classical
  have pick (s : Seed) : ∃ z : D, s∈S → aeval z (cleared k)=0 ∧
      view (k.log2+s.a) z = view (k.log2+s.a) s.r := by
    by_cases mem : s∈S
    · obtain ⟨z,p⟩ := branch_root hk (ok s mem)
      exact ⟨z,fun _ => p⟩
    · exact ⟨0,fun h => (mem h).elim⟩
  choose z spec using pick
  have inj : Set.InjOn z S := by
    intro a ha b hb eq
    apply away _ ha _ hb
    let d := k.log2+min a.a b.a
    have l := coarsen (show d≤k.log2+a.a by unfold d;omega) (spec a ha).2
    have r := coarsen (show d≤k.log2+b.a by unfold d;omega) (spec b hb).2
    rw [eq] at l
    have same := l.symm.trans r
    rw [map_natCast,map_natCast,ZMod.natCast_eq_natCast_iff] at same
    exact same
  refine ⟨S.image z,card_image_of_injOn inj,?_⟩
  intro w hw
  obtain ⟨s,mem,rfl⟩ := mem_image.mp hw
  exact (spec s mem).1

end Window.Slots
