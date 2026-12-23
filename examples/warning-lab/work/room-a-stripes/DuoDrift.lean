import OrdinaryWords

noncomputable section
namespace Stripes.Duo
open Finset

variable {e f c m a b : ℕ} {S T : Finset ℕ}

/-- Count successful indices in an arbitrary ordinary interval, written
    as its starting point and its length. -/
def seen (S : Finset ℕ) (e a n : ℕ) := (range n).filter fun j => (a+j)%2^e ∈ S

def drift (S : Finset ℕ) (e c : ℕ) :=
  ∀ a n, |((seen S e a n).card:ℝ)-n*((S.card:ℝ)/2^e)| ≤ c

theorem translate (a j u : ℕ) (live : 0<m) (small : u<m) :
    (a+j)%m=u ↔ j%m=(u+(m-a%m))%m := by
  have top := Nat.mod_lt a live
  have back : a+(m-a%m) ≡ 0 [MOD m] := by
    rw [Nat.ModEq,← Nat.mod_add_mod]
    rw [Nat.add_sub_of_le top.le,Nat.mod_self,Nat.zero_mod]
  constructor
  · intro eq
    have old : a+j ≡ u [MOD m] := by rw [Nat.ModEq,eq,Nat.mod_eq_of_lt small]
    have step := old.add_right (m-a%m)
    rw [add_right_comm] at step
    exact (by simpa using back.symm.add_right j : j ≡ a+(m-a%m)+j [MOD m]).trans step
  intro eq
  have step := Nat.ModEq.add_left a (show j ≡ u+(m-a%m) [MOD m] from eq)
  rw [← add_assoc,add_right_comm] at step
  have endAt : a+j ≡ u [MOD m] := step.trans (by simpa using back.add_right u)
  rwa [Nat.ModEq,Nat.mod_eq_of_lt small] at endAt

theorem rotate (low : ∀ j ∈ S, j < 2^e) (a n : ℕ) :
    ∃ T : Finset ℕ, (∀ j ∈ T, j<2^e) ∧ T.card=S.card ∧
      seen S e a n=RunMass.before n e T := by
  let fn := fun j : ℕ => (j+(2^e-a%2^e))%2^e
  have good : ∀ v ∈ S.image fn, v<2^e := by
    intro v mem
    obtain ⟨i,_,rfl⟩ := mem_image.mp mem
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have eq : seen S e a n=RunMass.before n e (S.image fn) := by
    ext j
    rw [seen,RunMass.before,mem_filter,mem_filter]
    apply and_congr_right
    intro _
    rw [mem_image]
    constructor
    · intro h
      exact ⟨_,h,((translate a j _ (Nat.two_pow_pos e) (low _ h)).mp rfl).symm⟩
    rintro ⟨i,mem,read⟩
    rwa [(translate a j i (Nat.two_pow_pos e) (low _ mem)).mpr read.symm]
  have qty : (S.image fn).card=S.card := by
    apply card_image_of_injOn
    intro i hi j hj diff
    have same : (i+(2^e-a%2^e)) ≡ (j+(2^e-a%2^e)) [MOD 2^e] := diff
    exact (Nat.ModEq.add_right_cancel' _ same).eq_of_lt_of_lt (low _ hi) (low _ hj)
  exact ⟨_,good,qty,eq⟩

theorem basic_drift (low : ∀ j ∈ S, j < 2^e) : drift S e S.card := by
  intro a n
  obtain ⟨T,good,qty,eq⟩ := rotate low a n
  have answer := RunMass.error good n
  rwa [eq,← qty]

theorem drift_sum (p : drift S e a) (q : drift T e b) (dis : Disjoint S T) :
    drift (S ∪ T) e (a+b) := by
  intro start n
  have relation : seen (S ∪ T) e start n = seen S e start n ∪ seen T e start n := by
    ext j;simp [seen,and_or_left]
  have apart : Disjoint (seen S e start n) (seen T e start n) :=
    disjoint_left.mpr fun _ h k => disjoint_left.mp dis (mem_filter.mp h).2 (mem_filter.mp k).2
  rw [relation,card_union_of_disjoint apart,card_union_of_disjoint dis]
  push_cast
  rw [add_div,mul_add,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (p start n) (q start n))

theorem drift_remove (p : drift S e a) (q : drift T e b) (sub : T ⊆ S) :
    drift (S \ T) e (a+b) := by
  intro start n
  have relation : seen (S \ T) e start n = seen S e start n \ seen T e start n := by
    ext j;simp only [seen,mem_filter,mem_sdiff];tauto
  have inside : seen T e start n ⊆ seen S e start n := by
    intro j mem
    exact mem_filter.mpr ⟨(mem_filter.mp mem).1,sub (mem_filter.mp mem).2⟩
  rw [relation,card_sdiff_of_subset inside,card_sdiff_of_subset sub,
    Nat.cast_sub (card_le_card inside),Nat.cast_sub (card_le_card sub),
    Nat.cast_add,sub_div,mul_sub,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (p start n) (q start n))

end Stripes.Duo
