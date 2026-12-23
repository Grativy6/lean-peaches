import MomentOrders
import ShortCut

noncomputable section
namespace Stripes.Moments
open Finset Center Density

variable {k a d n h s r j i e : ℕ}

theorem pow_cost (d j : ℕ) :
    Exact ((2:ℚ)^(d*j)) ((d:ℤ)*j) := by
  have two : padicValRat 2 (2:ℚ)=1 := by simpa using padicValRat.self (by decide : 1<2)
  exact ⟨by positivity,by rw [padicValRat.pow,two,Int.natCast_mul,mul_one]⟩

theorem price_at (base : 2 ≤ d) (small : e < 2^d) (big : e < i)
    (t : ℕ) (le : t ≤ Nat.log 2 i) (late : j ≤ 3) :
    (e:ℤ)+1 ≤ (i:ℤ)+d*(j:ℤ)-t*(j:ℤ) := by
  have go (u : ℕ) (hi : d ≤ u) : 2^d+3*(u-d) ≤ 2^u := by
    induction u,hi using Nat.le_induction with
    | base => simp
    | succ v ge ih =>
      have := Nat.pow_le_pow_right (by decide : 0<2) (base.trans ge)
      rw [pow_succ]
      omega
  by_cases low : t ≤ d
  · have := Nat.mul_le_mul_right j low
    omega
  have h := (go t (by omega)).trans ((Nat.pow_le_pow_right (by decide) le).trans
    (Nat.pow_log_le_self _ (by omega)))
  have mono := Nat.mul_le_mul_left (t-d) late
  rw [Nat.sub_mul] at mono
  omega

theorem atom_high (base : 2 ≤ d) (small : e < 2^d)
    (big : e < i) (le : i ≤ k) (below : a < i) (late : j ≤ 3) :
    High (atom a d k i j) ((e:ℤ)+1) := by
  obtain ⟨u,bound,ord⟩ := natural_difference below.ne
  rw [max_eq_right below.le] at bound
  have cost : Exact (((a:ℚ)-i)^j) ((u:ℤ)*j) :=
    ⟨pow_ne_zero _ ord.ne,by rw [padicValRat.pow,ord.eq,mul_comm]⟩
  have h := (((weight le).mul (pow_cost d j)).div cost).high
  have := price_at base small big _ bound late
  exact h.of_le (by omega)

def whole (k a d j : ℕ) : ℚ := 2^(d*j)*moment a k j

theorem all_terms (k a d j : ℕ) : whole k a d j = part k a d k j := by
  rw [whole,moment,mul_sum,part,outside]
  apply sum_congr rfl
  intro x _
  rw [atom,← mul_div_assoc,mul_comm]

theorem tail (base : 2 ≤ d) (small : e < 2^d) (old : a ≤ min k e)
    (late : j ≤ 3) :
    High (whole k a d j-part k a d (min k e) j) ((e:ℤ)+1) := by
  have sub : outside a (min k e) ⊆ outside a k := by
    apply erase_subset_erase
    exact range_mono (by omega)
  rw [all_terms,part,part,← sum_sdiff_eq_sub sub]
  apply High.sum
  intro i mem
  obtain ⟨inside,miss⟩ := mem_sdiff.mp mem
  obtain ⟨diff,lo⟩ := mem_erase.mp inside
  have le := mem_range_succ_iff.mp lo
  have big : min k e < i := by
    by_contra! no
    exact miss (mem_erase.mpr ⟨diff,mem_range_succ_iff.mpr no⟩)
  exact atom_high base small (by omega) le (by omega) late

theorem early_links (old : a ≤ n)
    (layer : Layer (onDisk a d (segment k n)) h r) (den : Layer (rest a d n) s 0) :
    Link (atQ (onDisk a d (segment k n)) 0) (w k a:ℚ) h s ∧
    ∀ j, 1 ≤ j → j ≤ 3 →
      Link (atQ (onDisk a d (segment k n)) j) (part k a d n j) h s := by
  have unit := visible (coeff_high den _) (coeff_top den)
  have z := link (y:=(w k a:ℚ)) (coeff_high layer 0) unit (by
    rw [at_zero old,sub_self];exact Or.inl rfl)
  have l := link (y:=part k a d n 1) (coeff_high layer 1) unit (by
    rw [at_one old,add_sub_cancel_right]
    exact z.cost (coeff_above den (by decide)))
  have q := link_neg (y:=part k a d n 2) (coeff_high layer 2) unit (by
    rw [at_two old,add_assoc,sub_add_cancel]
    exact (z.cost (coeff_above den (by decide))).add (l.cost (coeff_above den (by decide))))
  have c := link (y:=part k a d n 3) (coeff_high layer 3) unit (by
    rw [at_three old,add_sub_assoc,add_sub_cancel_right]
    exact (z.cost (coeff_above den (by decide))).add
      ((l.cost (coeff_above den (by decide))).sub (q.cost (coeff_above den (by decide)))))
  refine ⟨z,?_⟩
  intro j lo hi
  rcases (show j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl
  · exact l
  · exact q
  · exact c

theorem full_links (base : 2 ≤ d) (small : e < 2^d) (old : a ≤ min k e)
    (layer : Layer (onDisk a d (segment k (min k e))) h r)
    (den : Layer (rest a d (min k e)) s 0) (room : h ≤ s+e) :
    Link (atQ (onDisk a d (segment k (min k e))) 0) (w k a:ℚ) h s ∧
    ∀ j, 1 ≤ j → j ≤ 3 →
      Link (atQ (onDisk a d (segment k (min k e))) j) (whole k a d j) h s := by
  obtain ⟨z,rest⟩ := early_links old layer den
  exact ⟨z,fun j pos hi => (rest j pos hi).keep ((tail base small old hi).of_le (by omega))⟩

end Stripes.Moments
