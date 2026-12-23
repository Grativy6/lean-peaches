import DistanceLaw

noncomputable section
namespace Stripes.Full
open Polynomial Finset Window.K Window.Settling Window.Roots Window.Cover
open Window.Warning.Lift
open scoped Classical

def code (k : ℕ) (z : D) := (view k.log2 z).val

theorem code_iff {k a : ℕ} {z : D} (small : a < 2^k.log2) :
    code k z = a ↔ view k.log2 z = view k.log2 (a:D) := by
  rw [map_natCast]
  constructor
  · intro e
    rw [← e,code,ZMod.natCast_zmod_val]
  · intro h
    rw [code,h,ZMod.val_natCast,Nat.mod_eq_of_lt small]

def regularRoots (k : ℕ) :=
  (places k).filter (fun z => code k z ∈ live k.log2 k)

theorem regular_count (k : ℕ) (hk : 0 < k) :
    (regularRoots k).card = 2^zeros (k.log2+1) k := by
  rw [← live_card _ hk]
  apply le_antisymm
  · apply card_le_card_of_injOn (code k)
    · intro z hz
      exact (mem_filter.mp hz).2
    · intro z hz y hy h
      obtain ⟨rz,m⟩ := mem_filter.mp hz
      obtain ⟨ry,_⟩ := mem_filter.mp hy
      have small := mem_range.mp (mem_filter.mp m).1
      exact (unique hk m).unique ⟨rz,(code_iff small).mp rfl⟩ ⟨ry,(code_iff small).mp h.symm⟩
  · apply card_le_card_of_surjOn (code k)
    intro a ha
    obtain ⟨z,good,_⟩ := unique hk ha
    have eq := (code_iff (mem_range.mp (mem_filter.mp ha).1)).mpr good.2
    exact ⟨z,mem_filter.mpr ⟨good.1,by rw [eq];exact ha⟩,eq⟩

theorem bracket (k : ℕ) (hk : 0 < k) :
    2^zeros (k.log2+1) k ≤ (places k).card ∧ (places k).card ≤ k := by
  rw [← regular_count k hk]
  exact ⟨card_le_card (filter_subset _ _), Multiset.toFinset_card_le _ |>.trans
    ((card_roots' _).trans (binary_degree k).le)⟩

theorem dyadic_count (m : ℕ) : (places (2^m)).card = 2^m := by
  obtain ⟨a,b⟩ := bracket (2^m) (Nat.two_pow_pos _)
  rw [Nat.log2_two_pow,zeros,ite_eq_right (Nat.not_lt.mpr le_rfl),
      Nat.sub_self,(zeros_top _ _ (Nat.two_pow_pos _)).mpr rfl] at a
  exact le_antisymm b a

theorem dyadic_live (m a : ℕ) (small : a < 2^m) :
    a ∈ live (2^m).log2 (2^m) := by
  rw [Nat.log2_two_pow]
  exact mem_filter.mpr ⟨mem_range.mpr small,by simp [response,zero_limit]⟩

theorem every_class_iff (k : ℕ) (hk : 0 < k) :
    (∀ a < 2^k.log2, ∃ z : D, z ∈ places k ∧ Tracks k a z) ↔ k = 2^k.log2 := by
  constructor
  · intro all
    obtain ⟨lo,hi⟩ := Window.Binary.top k hk
    by_contra bad
    have lt : 1 < 2^k.log2 := by omega
    have liveOne := (tracks_iff hk lt).mp (all _ lt)
    have eq := (mem_filter.mp liveOne).2
    rw [response,ite_eq_left lo,saturated _ _ (by omega)] at eq
    contradiction
  · intro pow a lt
    apply (tracks_iff hk lt).mpr
    exact mem_filter.mpr ⟨mem_range.mpr lt,by rw [response,ite_eq_left pow.ge,
      Nat.sub_eq_zero_of_le pow.le,zero_limit]⟩

/-- One root per ending. On positive representatives 1 through 2^m,
    its first disagreement with the representative is at bit m+a. -/
theorem dyadic_position (m a : ℕ) (small : a ≤ 2^m) :
    ∃! z : D, z ∈ places (2^m) ∧
      ∀ b : ℕ, view (m+b) z = view (m+b) (a:D) ↔ b ≤ a := by
  let r := a % 2^m
  have lt : r < 2^m := Nat.mod_lt _ (Nat.two_pow_pos _)
  have mem := dyadic_live m r lt
  have eq : a ≡ r [MOD 2^(2^m).log2] := by
    rw [Nat.log2_two_pow,Nat.ModEq,Nat.mod_eq_of_lt lt]
  obtain ⟨z,found,only⟩ := unique (Nat.two_pow_pos _) mem
  refine ⟨z,⟨found.1,?_⟩,?_⟩
  · intro b
    have law := reads (Nat.two_pow_pos _) mem found a eq b
    rwa [Nat.log2_two_pow,saturated _ _ small,Nat.pow_dvd_pow_iff_le_right (by decide)] at law
  · rintro y ⟨root,dist⟩
    apply only
    refine ⟨root,?_⟩
    have same : view (2^m).log2 (a:D) = view (2^m).log2 (r:D) := by
      rw [map_natCast,map_natCast,ZMod.natCast_eq_natCast_iff];exact eq
    apply Eq.trans _ same
    rw [Nat.log2_two_pow]
    exact (dist 0).mpr (Nat.zero_le _)

end Stripes.Full
