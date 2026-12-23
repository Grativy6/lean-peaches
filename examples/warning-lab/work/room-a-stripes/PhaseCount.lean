import PhaseRoot

noncomputable section
namespace Stripes.Phase
open Polynomial Finset ComplexConjugate Window.Settling
open scoped Classical

def overC (k : ℕ) := (cleared k).map (Int.castRingHom ℂ)

theorem C_degree (k : ℕ) : (overC k).natDegree = k :=
  ((cleared_degree k).1.natDegree_map _).trans (cleared_degree k).2

theorem C_nonzero (k : ℕ) : overC k ≠ 0 := ((cleared_degree k).1.map _).ne_zero

theorem is_root {k : ℕ} {z : ℂ} (hit : F k z=0) : z ∈ (overC k).roots.toFinset := by
  rw [Multiset.mem_toFinset,mem_roots (C_nonzero k),IsRoot,overC,eval_map]
  exact hit

theorem F_conj (k : ℕ) (z : ℂ) : F k (conj z) = conj (F k z) := by
  have eq := eval_map_apply (p:=overC k) (starRingEnd ℂ) z
  have same : (overC k).map (starRingEnd ℂ) = overC k := by
    rw [overC,Polynomial.map_map,RingHom.ext_int
      ((starRingEnd ℂ).comp (Int.castRingHom ℂ)) (Int.castRingHom ℂ)]
  rw [same,overC,eval_map,eval_map] at eq
  exact eq

theorem odd_root (n : ℕ) : F (2*n+1) (-1)=0 := by
  induction n with
  | zero => simp [F,cleared,falling]
  | succ n ih =>
    rw [show 2*(n+1)+1=(2*n+1)+1+1 by omega,F_succ,F_succ,ih,
      fall_succ (2*n+1+1)]
    ring

theorem upper_roots (k : ℕ) :
    ∃ s : Finset ℂ, s.card=k/2 ∧ ∀ z∈s, 0<z.im ∧ F k z=0 := by
  have pick (i : Fin (k/2)) : ∃ z : ℂ, 0<z.im ∧ F k z=0 ∧
      phase k z = 2*Real.pi*(i.val+1:ℕ) :=
    phase_root k (i.val+1) (by omega) (by omega)
  choose z spec using pick
  have inj : Function.Injective z := by
    intro i j eq
    have q := (spec i).2.2
    rw [eq,(spec j).2.2] at q
    have same := mul_left_cancel₀ (by positivity : 2*Real.pi ≠ 0) q
    exact Fin.ext (Nat.succ.inj (Nat.cast_injective same.symm))
  refine ⟨univ.image z,by rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin],?_⟩
  intro w mem
  obtain ⟨i,_,rfl⟩ := mem_image.mp mem
  exact ⟨(spec i).1,(spec i).2.1⟩

theorem pairs (k : ℕ) :
    ∃ s : Finset ℂ, s.card=2*(k/2) ∧ ∀ z∈s, z.im ≠ 0 ∧ F k z=0 := by
  obtain ⟨s,card,ok⟩ := upper_roots k
  let u := s.image (starRingEnd ℂ)
  have lower (z : ℂ) (mem : z ∈ u) : z.im < 0 ∧ F k z=0 := by
    obtain ⟨x,h,rfl⟩ := mem_image.mp mem
    rw [Complex.conj_im,F_conj,(ok x h).2,map_zero]
    exact ⟨neg_neg_of_pos (ok x h).1,rfl⟩
  have dis : Disjoint s u := by
    rw [disjoint_left]
    exact fun x h m => (ok x h).1.not_ge (lower x m).1.le
  have inj : Function.Injective (starRingEnd ℂ) := fun x y e => by
    simpa using congrArg (starRingEnd ℂ) e
  refine ⟨s ∪ u,?_,?_⟩
  · rw [card_union_of_disjoint dis,show u.card=s.card from card_image_of_injective _ inj,
      card,two_mul]
  · intro x mem
    rcases mem_union.mp mem with h|h
    · exact ⟨(ok x h).1.ne',(ok x h).2⟩
    · exact ⟨(lower x h).1.ne,(lower x h).2⟩

theorem distinct_complex (k : ℕ) : (overC k).roots.toFinset.card=k := by
  obtain ⟨s,count,ok⟩ := pairs k
  have subset : s ⊆ (overC k).roots.toFinset := fun z mem => is_root (ok z mem).2
  apply le_antisymm (Multiset.toFinset_card_le _ |>.trans
    ((card_roots' _).trans (C_degree k).le))
  rcases Nat.even_or_odd k with ⟨n,e⟩|⟨n,e⟩
  · exact (show k ≤ s.card by omega).trans (card_le_card subset)
  · have root : (-1:ℂ) ∈ (overC k).roots.toFinset := by rw [e];exact is_root (odd_root n)
    have miss : (-1:ℂ) ∉ s := fun mem => (ok _ mem).1 (by simp)
    have enough := card_le_card (insert_subset root subset)
    rw [card_insert_of_notMem miss] at enough
    omega

theorem separated (k : ℕ) : (overC k).Separable := by
  have card : (overC k).roots.card=(overC k).natDegree :=
    le_antisymm (card_roots' _) (by
      have h := Multiset.toFinset_card_le (overC k).roots
      rw [distinct_complex] at h
      rwa [C_degree])
  apply (nodup_roots_iff_of_splits (C_nonzero k) (splits_iff_card_roots.mpr card)).mp
  rw [← Multiset.toFinset_card_eq_card_iff_nodup,card,C_degree,distinct_complex]

end Stripes.Phase
