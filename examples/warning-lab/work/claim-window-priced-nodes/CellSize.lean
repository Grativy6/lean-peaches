import OneBitShort
noncomputable section
namespace Window.Addresses
open Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {s : Finset ℕ} {F : R[X]} {i j x m B a d : ℕ} {f : ℕ → ℕ}

def cylinder (m d a : ℕ) := (range (2^m)).filter (fun n => n≡a [MOD 2^d])

theorem in_cell : x∈cylinder m d a ↔ x<2^m ∧ x≡a [MOD 2^d] := by
  rw [cylinder,mem_filter,mem_range]

theorem cylinder_size (a : ℕ) (lo : d≤m) : (cylinder m d a).card=2^(m-d) := by
  rw [←card_range (2^(m-d))]
  apply Finset.card_bij (fun n _ => n/2^d)
  · intro n hn
    rw [mem_range,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),Nat.pow_sub_mul_pow _ lo]
    exact (in_cell.mp hn).1
  · intro x hx y hy eq
    have e := (in_cell.mp hx).2.trans (in_cell.mp hy).2.symm
    change x%2^d=y%2^d at e
    rw [←Nat.mod_add_div x (2^d),←Nat.mod_add_div y (2^d),e,eq]
  · intro n hn
    rw [mem_range] at hn
    let b := a%2^d+2^d*n
    have small : a%2^d<2^d := Nat.mod_lt _ (Nat.two_pow_pos _)
    have bits : b%2^d=a%2^d := by unfold b;rw [Nat.add_mul_mod_self_left,Nat.mod_mod]
    have val : b/2^d=n := by
      have v := Nat.mod_add_div b (2^d)
      rw [bits] at v
      exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel
        (show a%2^d + 2^d*(b/2^d)=a%2^d + 2^d*n from v))
    refine ⟨b,in_cell.mpr ⟨?_,bits⟩,val⟩
    rw [←Nat.pow_sub_mul_pow 2 lo,←Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),val]
    exact hn

open Classical in
def matchesAt (F : R[X]) (m B : ℕ) :=
  (range (2^m)).filter (fun n => Passes F B n)

theorem is_match : x∈matchesAt F m B ↔ x < 2^m ∧ Passes F B x := by
  classical
  rw [matchesAt,mem_filter,mem_range]

def volume (s : Finset ℕ) (base : ℕ) := ∑ i ∈ s, 2^(rent s i-base)

theorem sum_cells (base : ℕ) (pos : ∀ i∈s, base≤rent s i) (pay : ∀ i∈s, rent s i≤B)
    (atRow : ℕ → ℕ) :
    (∑ i∈s, (cylinder (B-base) (lengths s B i) (atRow i)).card) = volume s base := by
  apply sum_congr rfl
  intro i hi
  have := pos i hi
  have := pay i hi
  rw [lengths,cylinder_size _ (by omega),show B-base-(B-rent s i)=rent s i-base by omega]

theorem Record.tiles (h : Record F s f) (pos : s.Nonempty)
    (low : ∀ i∈s, rent s i+f i≤B) (m : ℕ) :
    matchesAt F m B =
    s.biUnion (fun i => cylinder m (lengths s B i) (address F s f i B)) := by
  ext n
  simp only [is_match,h.complete pos low,mem_biUnion,in_cell,answer]
  grind

theorem Record.distinct (h : Record F s f) (low : ∀ i∈s, rent s i+f i≤B) (m : ℕ) :
    (s : Set ℕ).PairwiseDisjoint
      (fun i => cylinder m (lengths s B i) (address F s f i B)) := by
  rw [pairwiseDisjoint_iff]
  rintro i hi j hj ⟨n,hn⟩
  obtain ⟨p,q⟩ := mem_inter.mp hn
  exact h.only hi hj (low i hi) (low j hj) (in_cell.mp p).2 (in_cell.mp q).2

theorem Record.size (h : Record F s f) (pos : s.Nonempty)
    (low : ∀ i∈s, rent s i+f i≤B)
    (base : ℕ) (floor : ∀ i∈s, base≤rent s i) :
    (matchesAt F (B-base) B).card = volume s base := by
  rw [h.tiles pos low,card_biUnion (h.distinct low _)]
  exact sum_cells _ floor (fun i hi => (Nat.le_add_right _ _).trans (low i hi)) _

end Window.Addresses
