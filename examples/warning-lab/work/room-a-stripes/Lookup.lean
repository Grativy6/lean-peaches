import Addresses

namespace Stripes.Tree

/-- Follow the input's bits to a leaf. Return the tested width and
    whether this word is occupied. Only valid, tight trees give guarantees. -/
def query (k a d n : ℕ) : Cover → ℕ × Bool
  | .fork l r =>
    if n % 2^(d+1) = a then query k a (d+1) n l
    else query k (a+2^d) (d+1) n r
  | .leaf c _ code H x =>
    let y := n % 2^H
    (H,decide ((c < y ∧ y ≤ k) ∨ (code ≠ 0 ∧ y=x)))

noncomputable section
open Window.Roots Window.Settling Finset
open scoped Classical

def Matches (k n H : ℕ) (z : D) := z ∈ places k ∧ view H z = view H (n:D)
def Correct (k n : ℕ) (ans : ℕ × Bool) : Prop :=
  if ans.2 then ∃! z, Matches k n ans.1 z else ¬∃ z, Matches k n ans.1 z

variable {k a d c v code H x n : ℕ}

theorem word_matches {z : D} (lo : d ≤ H) (base : n%2^d=a) :
    Matches k n H z ↔ z ∈ actual k a d ∧ word H z = n%2^H := by
  rw [Matches,census_eq,actual,mem_filter]
  constructor
  · rintro ⟨mem,eq⟩
    refine ⟨⟨mem,(coarsen lo eq).trans ?_⟩,?_⟩
    · rw [map_natCast,map_natCast,ZMod.natCast_eq_natCast_iff,Nat.ModEq,←base,Nat.mod_mod]
    · rw [word,eq,map_natCast,ZMod.val_natCast]
  · rintro ⟨⟨mem,_⟩,w⟩
    refine ⟨mem,ZMod.val_injective _ ?_⟩
    rw [map_natCast,ZMod.val_natCast]
    exact w

theorem correct_leaf (test : accept k a d c v code H x)
    (tight : early a c + (actual k a d).card ≤ extra code + (tags k a d).card)
    (base : n%2^d=a) :
    Correct k n (query k a d n (.leaf c v code H x)) := by
  obtain ⟨eq,inj⟩ := leaf_bijection test tight
  have lo : d ≤ H := by
    simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at test
    exact test.1.1.1.2.2.1
  have fit : n%2^H%2^d=a := by rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow _ lo),base]
  have result : (∃ z, Matches k n H z) ↔
      (c < n%2^H ∧ n%2^H ≤ k) ∨ (code ≠ 0 ∧ n%2^H=x) := by
    have W : (∃ z, Matches k n H z) ↔ Wanted k a d c code x (n%2^H) := by
      rw [← label_iff,← eq,mem_image]
      exact exists_congr (fun _ => word_matches lo base)
    simpa only [Wanted,fit,true_and] using W
  simp only [Correct,query,decide_eq_true_eq]
  split
  · rename_i found
    obtain ⟨z,hit⟩ := result.mpr found
    refine ⟨z,hit,?_⟩
    intro y ok
    have l := (word_matches lo base).mp ok
    have r := (word_matches lo base).mp hit
    exact inj l.1 r.1 (l.2.trans r.2.symm)
  · exact mt result.mp (by assumption)

theorem correct_tree {s : Cover} (test : valid k a d s)
    (tight : (tally a d s).2 + (actual k a d).card ≤
       (tally a d s).1 + (tags k a d).card)
    (base : n%2^d=a) : Correct k n (query k a d n s) := by
  induction s generalizing a d with
  | leaf c v code H x =>
    rw [valid] at test
    exact correct_leaf test tight base
  | fork p q l r =>
    simp only [valid,Bool.and_eq_true] at test
    have lo : a < 2^d := base ▸ Nat.mod_lt n (Nat.two_pow_pos d)
    have pcap := certified test.1 (by rw [pow_succ];omega)
    have qcap := certified test.2 (by rw [pow_succ];omega)
    have left := tag_split k a d
    have right := actual_split k a d lo
    rw [tally] at tight
    dsimp only at tight
    rw [query]
    split
    · exact l test.1 (by omega) (by assumption)
    · rename_i miss
      apply r test.2 (by omega)
      have rem : n%2^(d+1)%2^d=a := by
        rw [Nat.mod_mod_of_dvd n (pow_dvd_pow _ (by omega)),base]
      have lt : n%2^(d+1) < 2^d*2 := by rw [← pow_succ];exact Nat.mod_lt _ (Nat.two_pow_pos _)
      have high : 2^d ≤ n%2^(d+1) := by
        by_contra! bad
        exact miss ((Nat.mod_eq_of_lt bad).symm.trans rem)
      rw [Nat.mod_eq_sub_mod high,Nat.mod_eq_of_lt (by omega)] at rem
      omega

theorem complete_lookup {s : Cover} (good : valid k 0 0 s)
    (cap : (tally 0 0 s).2 + (places k).card ≤ (tally 0 0 s).1 + (k+1)) (n : ℕ) :
    Correct k n (query k 0 0 n s) := by
  apply correct_tree good _ (by simp [Nat.mod_one])
  have all : tags k 0 0 = range (k+1) := by simp [tags,Nat.mod_one]
  rw [all,card_range]
  rw [census_eq] at cap
  exact (Nat.add_le_add_left (card_le_card (filter_subset _ _)) _).trans cap

end
end Stripes.Tree
