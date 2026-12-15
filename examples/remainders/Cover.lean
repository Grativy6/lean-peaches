import Originals
import Mathlib.Tactic

/-! Encode an arbitrary finite set cover by remainders. Name each item by
a different odd prime. The output list has exactly one extra original, 0. -/
namespace PrimeWorkshop.Cover
open CleanPeaches.Residue

abbrev Family := List (Finset ℕ)

structure Labels (s : Finset ℕ) : Prop where
  present : s.Nonempty
  prime : ∀ p ∈ s, Nat.Prime p
  odd : 2 ∉ s

def covers (s : Finset ℕ) (xs : Family) := ∀ p ∈ s, ∃ x ∈ xs, p ∈ x

/-- Omit each factor whose requirement the option covers. -/
def code (s x : Finset ℕ) : ℕ := (s \ x).prod id

def encode (s : Finset ℕ) (xs : Family) := 0 :: xs.map (code s)

variable {s t : Finset ℕ} {xs ys : Family}

theorem factor (h : Labels s) (t : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    p ∣ code s t ↔ p ∈ s ∧ p ∉ t := by
  constructor
  · intro dvd
    obtain ⟨q,hq,d⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff id).mp dvd
    obtain ⟨mem,miss⟩ := Finset.mem_sdiff.mp hq
    have eq := ((h.prime _ mem).dvd_iff_eq hp.ne_one).mp d
    exact eq ▸ And.intro mem miss
  · intro cond
    exact Finset.dvd_prod_of_mem id (Finset.mem_sdiff.mpr cond)

/-- If the options cover all labels, only the trivial modulus agrees.
Conversely, one uncovered label yields unanimity at that prime. -/
theorem criterion (h : Labels s) (xs : Family) :
    summarize (encode s xs) = some (make 1 0) ↔ covers s xs := by
  have zero : 0 ∈ encode s xs := List.mem_cons_self
  constructor
  · intro ok p hp
    by_contra! miss
    have dvd : p ∣ (make 1 0).period := by
      rw [Originals.rooted ok zero]
      intro x hx
      simp only [encode,List.mem_cons,List.mem_map] at hx
      rcases hx with rfl|⟨t,mem,rfl⟩
      · rfl
      simpa using Nat.mod_eq_zero_of_dvd ((factor h t (h.prime _ hp)).mpr ⟨hp,miss t mem⟩)
    exact (h.prime p hp).not_dvd_one dvd
  · intro cov
    obtain ⟨c,e⟩ := Originals.present zero
    have period : c.period = 1 := by
      by_contra neq
      obtain ⟨p,prime,dvd⟩ := Nat.exists_prime_and_dvd neq
      have all (t) (ht : t ∈ xs) : p ∈ s ∧ p ∉ t := by
        have mem : code s t ∈ encode s xs := List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t,ht,rfl⟩)
        apply (factor h t prime).mp
        have eq := (Originals.rooted e zero _).mp dvd (code s t) mem
        exact Nat.dvd_of_mod_eq_zero (by simpa using eq)
      obtain ⟨q,hq⟩ := h.present
      obtain ⟨t,mem,_⟩ := cov q hq
      obtain ⟨u,hu,good⟩ := cov _ (all t mem).1
      exact (all u hu).2 good
    rw [e]
    exact congrArg some (Class.ext period (by simp [Originals.shared e zero,make]))

theorem zero_required (h : Labels s) (xs : Family) :
    summarize (xs.map (code s)) ≠ some (make 1 0) := by
  intro e
  have agree2 : agree (summarize (xs.map (code s))) 2 1 := by
    rw [agrees_iff]
    intro x hx
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
    have no : ¬2 ∣ code s t := fun d => h.odd (((factor h t (by decide : Nat.Prime 2)).mp d).1)
    omega
  rw [e,meaning] at agree2
  exact (by decide : ¬2 ∣ 1) agree2.1

/-- Every correct original sublist consists of the zero and some options
that cover the universe. The second branch of the equivalence provides
the actual sublist of options, even if codes repeat. -/
theorem retains (h : Labels s) (all : covers s xs) (zs : List ℕ) :
    zs.Sublist (encode s xs) ∧ summarize zs = summarize (encode s xs) ↔
    ∃ ys, ys.Sublist xs ∧ covers s ys ∧ zs = encode s ys := by
  rw [(criterion h xs).mpr all]
  constructor
  · rintro ⟨sub,same⟩
    rcases List.sublist_cons_iff.mp sub with del|⟨ys,rfl,inc⟩
    · obtain ⟨u,_,rfl⟩ := List.sublist_map_iff.mp del
      exact (zero_required h u same).elim
    obtain ⟨u,le,rfl⟩ := List.sublist_map_iff.mp inc
    exact ⟨u,le,(criterion h u).mp same,rfl⟩
  · rintro ⟨ys,le,cov,rfl⟩
    exact ⟨(le.map (code s)).cons_cons 0,(criterion h _).mpr cov⟩

theorem budget (h : Labels s) (all : covers s xs) (k : ℕ) :
    (∃ zs, zs.Sublist (encode s xs) ∧ summarize zs = summarize (encode s xs) ∧
       zs.length ≤ k+1) ↔
    ∃ ys, ys.Sublist xs ∧ covers s ys ∧ ys.length ≤ k := by
  constructor
  · rintro ⟨zs,sub,e,le⟩
    obtain ⟨ys,inc,cov,rfl⟩ := (retains h all _).mp ⟨sub,e⟩
    exact ⟨ys,inc,cov,by simpa [encode] using le⟩
  · rintro ⟨ys,inc,cov,le⟩
    obtain ⟨sub,same⟩ := (retains h all (encode s ys)).mpr ⟨ys,inc,cov,rfl⟩
    exact ⟨_,sub,same,by simpa [encode] using le⟩

end PrimeWorkshop.Cover
