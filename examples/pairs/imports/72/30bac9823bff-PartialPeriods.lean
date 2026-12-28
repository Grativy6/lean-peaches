import ShareControls

/- A full period can start anywhere. For a set determined by e bits it
   suffices to charge one incomplete period of length 2^e. -/
noncomputable section
namespace Fragments
open Finset Stripes
open scoped Classical

abbrev P : ℕ := 2^83
def seen (S : Finset ℕ) (k : ℕ) := k%P ∈ S
def part (S : Finset ℕ) (a n : ℕ) :=
  (range n).filter fun i => seen S (a+i)

def Small (S : Finset ℕ) := ∀ k ∈ S,k<P
def Short (S : Finset ℕ) (e : ℕ) :=
  ∀ k l : ℕ, k%2^e=l%2^e → (seen S k ↔ seen S l)
def Price (S : Finset ℕ) (b : ℕ) :=
  ∀ a n, n*S.card ≤ P*((part S a n).card+b)

variable {S T : Finset ℕ} {e f n r s : ℕ}

theorem plus (S : Finset ℕ) (a n m : ℕ) :
    (part S a (n+m)).card=(part S a n).card+(part S (a+n) m).card := by
  simp only [part,card_filter,sum_range_add,add_assoc]

theorem whole (A : Short S e) (a : ℕ) :
    (part S a (2^e)).card=(part S 0 (2^e)).card := by
  have eq : part S (2^e) a=part S 0 a := by
    ext i
    simp only [part,mem_filter,zero_add]
    rw [A (2^e+i) i (by rw [Nat.add_mod_left])]
  have h := plus S 0 (2^e) a
  rw [zero_add,eq,add_comm (2^e),plus,zero_add] at h
  omega

theorem repeat_count (A : Short S e) (a m : ℕ) :
    (part S a (2^e*m)).card=m*(part S 0 (2^e)).card := by
  induction m with
  | zero => simp [part]
  | succ m ih => rw [Nat.mul_succ,plus,ih,whole A (a+2^e*m),Nat.succ_mul]

theorem volume (A : Short S e) (B : Small S) (le : e≤83) :
    S.card=2^(83-e)*(part S 0 (2^e)).card := by
  have T : part S 0 P=S := by
    ext k
    rw [part,mem_filter,mem_range,zero_add,seen]
    exact ⟨fun ⟨L,H⟩ => by rwa [Nat.mod_eq_of_lt L] at H,
      fun H => ⟨B _ H,by rwa [Nat.mod_eq_of_lt (B _ H)]⟩⟩
  have J := repeat_count A 0 (2^(83-e))
  rw [←pow_add,Nat.add_sub_of_le le,T] at J
  exact J

theorem floors (A : Short S e) (a n : ℕ) :
    (n/2^e)*(part S 0 (2^e)).card≤(part S a n).card := by
  rw [←repeat_count A]
  exact card_le_card (filter_subset_filter _ (range_mono (Nat.mul_div_le _ _)))

theorem circular (B : Small S) (a n : ℕ) :
    (n/P)*S.card≤(part S a n).card := by
  have A : Short S 83 := by intro i j h;unfold seen;rw [h]
  have V := volume A B le_rfl
  simp only [Nat.sub_self,pow_zero,one_mul] at V
  rw [V]
  exact floors A a n

theorem by_scale (A : Short S e) (B : Small S) (le : e≤83)
    (amount : S.card≤2^(83-e)*r) : Price S r := by
  intro a n
  let c := (part S 0 (2^e)).card
  have W := volume A B le
  rw [W] at amount ⊢
  have U : c≤r := Nat.le_of_mul_le_mul_left amount (Nat.two_pow_pos _)
  have H : n≤2^e*(n/2^e+1) := by
    have := Nat.div_add_mod n (2^e)
    have := Nat.mod_lt n (Nat.two_pow_pos e)
    rw [mul_add,mul_one]
    omega
  calc
    _ ≤ (2^e*(n/2^e+1))*(2^(83-e)*c) := Nat.mul_le_mul_right _ H
    _ = (2^e*2^(83-e))*(n/2^e*c+c) := by ring
    _ ≤ _ := by
      rw [←pow_add,Nat.add_sub_of_le le]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add (floors A a n) U)

theorem Price.raise (X : Price S r) (le : r≤s) : Price S s := by
  intro a n
  exact (X a n).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left le _))

theorem Price.join (A : Price S r) (B : Price T s) (apart : Disjoint S T) :
    Price (S ∪ T) (r+s) := by
  intro a n
  have merge : part (S ∪ T) a n=part S a n ∪ part T a n := by
    ext i
    rw [part,part,part,mem_union,mem_filter,mem_filter,mem_filter]
    simp only [seen,mem_union]
    tauto
  have split : Disjoint (part S a n) (part T a n) := by
    apply disjoint_left.mpr
    intro i l h
    exact disjoint_left.mp apart (mem_filter.mp l).2 (mem_filter.mp h).2
  rw [card_union_of_disjoint apart,merge,card_union_of_disjoint split,mul_add,
    show (part S a n).card+(part T a n).card+(r+s)=
    (part S a n).card+r+((part T a n).card+s) by omega,mul_add P]
  exact Nat.add_le_add (A a n) (B a n)

theorem Short.more (A : Short S e) (le : e≤f) : Short S f := by
  intro i j eq
  exact A i j ((Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 le)) (show i ≡ j [MOD 2^f] from eq))

theorem step (A : Short S e) (B : Short T f) (C : Small T) (le : e≤f) (hi : f≤83)
    (H : S⊆T) (U : Price S r) (N : T.card≤S.card+2^(83-f)*s) :
    Price T (r+s) := by
  have E : Short (T \ S) f := by
    intro i j eq
    simp only [seen,mem_sdiff] at *
    exact and_congr (B i j eq) (not_congr (A.more le i j eq))
  have V := by_scale E (fun k h => C k (mem_sdiff.mp h).1) hi
    (r:=s) (by rw [card_sdiff_of_subset H];omega)
  have Z := U.join V disjoint_sdiff
  rwa [union_comm,sdiff_union_of_subset H] at Z

end Fragments
