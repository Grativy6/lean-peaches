import ShortCircuit
import Transfer

namespace Window.Settling
open Window.Cover Window.Census Finset

theorem constant_reports (n : ℕ) : Reports (n:D) (fun _ => n) :=
  fun _ => map_natCast _ _

-- Among k distinct candidates sharing a prefix there is a fixed
-- whole number whose refinements eventually have a common count.
theorem always_possible (k b r : ℕ) (hk : 0<k) :
    ∃ i < k, Fixed k (fun _ => r+2^b*i) := by
  classical
  let f := fun i : ℕ => ((r+2^b*i:ℕ) : D)
  have inj : Function.Injective f := by
    intro i j eq
    have same : r+2^b*i = r+2^b*j := Nat.cast_injective (R:=D) eq
    exact Nat.mul_left_cancel (Nat.two_pow_pos b) (Nat.add_left_cancel same)
  by_contra! all
  have fail (z : D) (h : z ∈ (range k).image f) : Exceptional k z := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (exceptional_iff hk (constant_reports _)).mpr (all _ (mem_range.mp hi))
  have le := exceptional_count k hk _ fail
  rw [card_image_of_injective _ inj,card_range] at le
  omega

theorem finite_yes (k b r : ℕ) (hk : 0<k) :
    ∃ z < 2^b*k, z ≡ r [MOD 2^b] ∧ Fixed k (fun _ => z) := by
  let t := r%2^b
  have lt : t<2^b := Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨i,le,steady⟩ := always_possible k b t hk
  refine ⟨t+2^b*i,?_,?_,steady⟩
  · have upper := Nat.mul_le_mul_left (2^b) (show i+1 ≤ k from le)
    rw [Nat.mul_succ] at upper
    omega
  · rw [Nat.ModEq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]

-- Even exact counts at every smaller precision cannot distinguish
-- the two continuations supplied here.
theorem fork_anywhere {k : ℕ} {y : ℕ → ℕ} (hk : 0<k) (s : Stream y) (b : ℕ) :
    ∃ z < 2^b*k, Fixed k (fun _ => z) ∧ ∀ a ≤ b,
       y a ≡ z [MOD 2^a] ∧ rows k a (y a) = rows k a z := by
  obtain ⟨z,lt,eq,h⟩ := finite_yes k b (y b) hk
  refine ⟨z,lt,h,?_⟩
  intro a le
  have same := (s a b le).trans (eq.symm.of_dvd (Nat.pow_dvd_pow _ le))
  exact ⟨same,by unfold rows;rw [show y a%2^a=z%2^a from same]⟩

theorem no_negative_label (k b : ℕ) (hk : 0<k) (label : ℕ → Bool)
    (sound : ∀ y, Stream y → label (y b%2^b) = true → ¬Fixed k y) :
    ∀ r < 2^b, label r = false := by
  intro r lt
  obtain ⟨z,_,eq,h⟩ := finite_yes k b r hk
  by_contra! wrong
  have c : label (z%2^b) = true := by
    rw [show z%2^b=r%2^b from eq,Nat.mod_eq_of_lt lt]
    cases e : label r <;> simp_all
  exact sound (fun _ => z) (fun _ _ _ => Nat.ModEq.refl _) c h

theorem same_observation (b : ℕ) :
    ¬Fixed 3 signal ∧ Fixed 3 (fun _ => signal b) ∧
    ∀ i ≤ b, rows 3 i (signal i) = rows 3 i (signal b) := by
  refine ⟨never,prime_constant 3 _ (by decide),?_⟩
  intro i le
  unfold rows
  rw [show signal i%2^i = signal b%2^i from coherent i b le]

end Window.Settling
