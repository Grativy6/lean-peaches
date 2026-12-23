import RunRule
import SmallerCut

noncomputable section
namespace Stripes.Run
open Center Address Frequency Window.K Finset

variable {a n p k b e x y t : ℕ}

def width (k a p : ℕ) := cost k a + p - 1 - level k a p

def RowTest (a : ℕ) : Prop := ∀ b < a, ¬ High (moment a b 1) ((a-bits a-2:ℕ):ℤ)

theorem Shape.even (g : Shape a n p) : 2 ∣ a := by
  have gap := g.gap
  have len := g.length
  have left := dvd_pow_self 2 (by omega : p ≠ 0)
  have right := dvd_pow_self 2 (by omega : n ≠ 0)
  have := g.form
  omega

theorem Shape.row_test (g : Shape a n p) (large : 65536 ≤ a) : RowTest a := by
  have big : 16 ≤ bits a := Nat.le_log_of_pow_le (by decide) large
  have low := Nat.pow_log_le_self 2 (by omega : a≠0)
  intro b less paid
  have high := dvd_trans (pow_dvd_pow 2
    (by unfold request;omega : request a (bits a) ≤ a-bits a-2)) (room_value less paid)
  have := center_sixteen big low (below a) less high
  have := g.even
  omega

theorem Shape.width_eq (g : Shape a n p) (k : ℕ) :
    (width k a p:ℤ)+1-p=target k a p ∧ 1 ≤ width k a p := by
  have := (g.restrictions k).1
  have gap := g.gap
  unfold width target at *
  omega

theorem parity_of_mod (low : 1 ≤ e) (same : k%2^e=x%2^e) : k%2=x%2 := by
  have dv : 2 ∣ 2^e := dvd_pow_self _ (by omega : e≠0)
  rw [← Nat.mod_mod_of_dvd k dv,← Nat.mod_mod_of_dvd x dv,same]

theorem Shape.inside (g : Shape a n p) (test : RowTest a) (le : a ≤ k)
    (hit : High (moment a k 1) (target k a p)) : a ≤ k%2^(width k a p) := by
  let b := k%2^(width k a p)
  by_contra! small
  have short : b < a := small
  have same : k%2^(width k a p)=b%2^(width k a p) := by simp [b]
  obtain ⟨price,low⟩ := g.width_eq k
  have change := (g.reflect (parity_of_mod low same)).mpr same
  rw [price] at change
  have old : High (moment a b 1) (target k a p) := by
    simpa using change.add hit
  have dv : 2^(width k a p) ∣ k-b := Nat.dvd_sub_mod _
  have carry := choose_change b (k-b) _ a dv
  rw [Nat.sub_add_cancel (show b ≤ k from Nat.mod_le _ _),Nat.choose_eq_zero_of_lt short,
    Nat.sub_zero] at carry
  have lift : 2^(width k a p-bits a) ∣ k.choose a := by
    by_cases l : width k a p ≤ bits a
    · simp [Nat.sub_eq_zero_of_le l]
    apply (Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos (bits a))).mp
    rw [← pow_add,Nat.add_sub_of_le (by omega : bits a ≤ width k a p)]
    exact carry
  have lower := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.choose_pos le).ne').mp lift
  have range := (g.restrictions k).1
  apply test b short
  apply old.of_le
  unfold width target level cost at *
  omega

theorem borrow_cut (small : a ≤ k%2^e) :
    (k.choose a).factorization 2=
      ((Ico 1 e).filter (fun t => 2^t ≤ a%2^t+(k-a)%2^t)).card := by
  have le := small.trans (Nat.mod_le _ _)
  let N := max e (Nat.log 2 k+1)
  rw [Nat.factorization_choose Nat.prime_two le
        (by unfold N;omega : Nat.log 2 k < N)]
  congr 1
  ext t
  simp only [mem_filter,mem_Ico]
  constructor
  · rintro ⟨⟨early,_⟩,paid⟩
    refine ⟨⟨early,?_⟩,paid⟩
    by_contra! side
    have h := Nat.mod_le (k%2^t) (2^e)
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 side)] at h
    have ok := small.trans h
    have upper := Nat.mod_lt k (Nat.two_pow_pos t)
    have eq : k ≡ k%2^t [MOD 2^t] := by simp [Nat.ModEq]
    have diff := Nat.ModEq.sub_right le ok eq
    unfold Nat.ModEq at diff
    rw [Nat.mod_eq_of_lt (by omega : k%2^t-a<2^t)] at diff
    rw [diff,Nat.mod_eq_of_lt (by omega : a<2^t)] at paid
    omega
  · rintro ⟨⟨lo,lt⟩,paid⟩
    exact ⟨⟨lo,lt.trans_le (le_max_left _ _)⟩,paid⟩

theorem equal_cost (inside : a ≤ x%2^e) (same : x%2^e=y%2^e) :
    cost x a=cost y a := by
  have other : a ≤ y%2^e := same ▸ inside
  rw [cost,cost,borrow_cut inside,borrow_cut other]
  congr 2
  ext t
  simp only [mem_filter,mem_Ico]
  by_cases lt : t < e
  · have low : x-a ≡ y-a [MOD 2^t] :=
      Nat.ModEq.of_dvd (pow_dvd_pow 2 lt.le)
        (Nat.ModEq.sub_right (inside.trans (Nat.mod_le _ _))
          (other.trans (Nat.mod_le _ _)) (show x ≡ y [MOD 2^e] from same))
    rw [show (x-a)%2^t=(y-a)%2^t from low]
  · simp [lt]

end Stripes.Run
