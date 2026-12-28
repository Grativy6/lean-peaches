import ThreeWords
import Fare46

namespace Tight46
open Window.FalseRows Window.Warning Window.Missing Window.Samples Window.K
open Finset

def need (n : ℕ) := Fare46.fee 3805 n.log2
def qualifies (n : ℕ) := ThreeWords.top≤n.log2 ∧ 2^need n ∣ ways n 46
def tag (n : ℕ) := n%512

variable {x y d : ℕ}

-- This is the length-independent part of Slots46.near.
lemma same_cell (dx : 2^16 ∣ ways x 46) (dy : 2^16 ∣ ways y 46)
    (eq : tag x=tag y) : x%2^13=y%2^13 := by
  have i : Set.InjOn (fun n => n%2^9) (↑(support 46 13 16 0) : Set ℕ) := by
    apply card_image_iff.mp
    rw [←projection (by decide),width13 le_rfl,at46 (by decide),
      Window.Missing.count46.1,Window.Missing.count46.2.2.1]
  exact i (support_iff.mpr ⟨_,Nat.zero_le _,dx,rfl⟩) (support_iff.mpr ⟨_,Nat.zero_le _,dy,rfl⟩)
    (by simp only [Nat.mod_mod_of_dvd _ (by decide : 2^9 ∣ 2^13)]; exact eq)

theorem core (deep : 16≤d) (dx : 2^d ∣ ways x 46) (dy : 2^d ∣ ways y 46)
    (same : tag x=tag y) : x%2^(d-3)=y%2^(d-3) := by
  have a := dvd_trans (Nat.pow_dvd_pow 2 deep) dx
  have e := same_cell a (dvd_trans (Nat.pow_dvd_pow 2 deep) dy) same
  obtain ⟨v,c⟩ := deep_cell x a
  have cap := (unpack c).2.1
  exact ThreeWords.same_at c rfl e.symm (by omega)
    (dvd_trans (Nat.pow_dvd_pow 2 (by omega)) dx) (dvd_trans (Nat.pow_dvd_pow 2 (by omega)) dy)

def pair (d : ℕ) :=
  ∃ x : ℕ, x%2^13=37 ∧ 2^d ∣ ways x 46 ∧ 2^d ∣ ways (x+2^(d-3)) 46 ∧
    tag x=tag (x+2^(d-3)) ∧ (x+2^(d-3))%2^(d-3+1)≠x%2^(d-3+1)

theorem sharp (deep : 16≤d) : pair d := by
  have c : cell 37 16 := by unfold cell;decide +kernel
  obtain ⟨y,p⟩ := reached c (d-16)
  let a := address 37 y
  have bit : a%2^13=37 := low c y
  have e : (a+2^(d-3))%2^(d-3)=a%2^(d-3) := Nat.add_mod_right _ _
  have b := (low_places (by omega : 13≤d-3) e).trans bit
  rw [Nat.add_sub_of_le deep] at p
  refine ⟨a,bit,p,?_,(low_places (by omega : 9≤d-3) e).symm,?_⟩
  · have w := (translated c b bit (d-16))
    rw [Nat.add_sub_of_le deep,show 13+(d-16)=d-3 by omega] at w
    exact Nat.dvd_of_mod_eq_zero ((w.mpr e).trans (Nat.mod_eq_zero_of_dvd p))
  · intro h
    have eq : a ≡ a+2^(d-3) [MOD 2^(d-3+1)] := h.symm
    have dv := (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mp eq
    rw [Nat.add_sub_cancel_left] at dv
    exact (Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self _)).not_ge
      (Nat.le_of_dvd (Nat.two_pow_pos _) dv)

lemma amount_floor (l : ThreeWords.top≤x.log2) :
    16≤need x ∧ need x≤46*(x.log2-7) := by
  unfold ThreeWords.top at l
  unfold need Fare46.fee
  omega

theorem catches (h : Extra x 46) (l : ThreeWords.top≤x.log2) : qualifies x :=
  ⟨l,ThreeWords.size h (amount_floor l).2⟩

lemma length_mono (ord : x≤y) : need x≤need y := by
  unfold need Fare46.fee
  have mono : x.log2 ≤ y.log2 := by
    by_cases ex : x=0
    · rw [ex]; exact Nat.zero_le _
    exact (Nat.le_log2 (by omega : y≠0)).mpr ((Nat.log2_self_le ex).trans ord)
  exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ mono) _)

theorem amount_close (a : qualifies x) (b : qualifies y) (lt : x<y) (same : tag x=tag y) :
    2^(need x-3) ∣ y-x :=
  (Nat.modEq_iff_dvd' lt.le).mp (core (amount_floor a.1).1 a.2
    (dvd_trans (Nat.pow_dvd_pow _ (length_mono lt.le)) b.2) same)

end Tight46
