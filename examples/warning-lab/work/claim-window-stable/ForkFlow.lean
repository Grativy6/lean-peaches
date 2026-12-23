import Price

namespace Window.Census
open Window.K Window.Cover Window.Warning Lift Finset

-- A parent position x has two extensions, x and x+q where q is
-- the old period. Mixed parents send one extension to each child.
-- A locked parent sends both to the same child.
def mixed (k b y : ℕ) :=
  ((rows k b y).filter fun n => response (2^k.log2) n k % 2 = 1).card

def locked (k b z : ℕ) :=
  ((range (2^(k.log2+b))).filter fun n =>
    response (2^k.log2) n k % 2 = 0 ∧ ways n k % 2^(b+1) = z%2^(b+1)).card

theorem mixed_formula (k b y : ℕ) (hk : 0<k) (pos : 0<b) :
    mixed k b y = 2^zeros (k.log2+1) k := by
  cases b with
  | zero => omega
  | succ b =>
    rw [←deepest_count _ b y hk,mixed]
    apply card_bij (fun n _ => (k.log2+(b+1),n))
    · exact fun n hn => (at_depth k b y n hk).mpr (mem_filter.mp hn)
    · exact fun _ _ _ _ he => (Prod.mk.inj he).2
    · intro a ha
      have e : (k.log2+(b+1),a.2)=a := Prod.ext (mem_filter.mp ha).2.symm rfl
      exact ⟨_,mem_filter.mpr ((at_depth _ _ _ _ hk).mp (by rw [e];exact ha)),e⟩

theorem second_choice (k b n : ℕ) :
    ways (n+2^(k.log2+b)) k % 2^(b+1) =
    (ways n k + 2^b*(response (2^k.log2) n k%2))%2^(b+1) := by
  have hi : k < 2*2^k.log2 := by
    have h := Nat.lt_log2_self (n:=k)
    rwa [Nat.pow_succ'] at h
  have h := step _ _ n 0 b hi
  unfold column at h
  rwa [Nat.mul_zero,Nat.add_zero,Nat.zero_add,←Nat.pow_add] at h

theorem opposite_bits (d x z : ℕ) (pos : 0<d) :
    (if x%(d*2)=z%(d*2) then 1 else 0) +
      (if (x+d)%(d*2)=z%(d*2) then 1 else 0) =
      if x%d=z%d then 1 else 0 := by
  have bits (n : ℕ) : n%(d*2)=n%d ∨ n%(d*2)=n%d+d := by
    have lt := Nat.mod_lt n (show 0<d*2 by omega)
    have eq := Nat.mod_mod_of_dvd n (dvd_mul_right d 2)
    by_cases a : n%(d*2)<d
    · exact Or.inl ((Nat.mod_eq_of_lt a).symm.trans eq)
    · right
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega : n%(d*2)-d<d)] at eq
      omega
  have p := bits x
  have r := bits z
  have u := Nat.mod_lt x pos
  have v := Nat.mod_lt z pos
  have h : (x+d)%(d*2) = (x%(d*2)+d)%(d*2) := (Nat.mod_add_mod _ _ _).symm
  rw [h]
  rcases p with p|p
  · rw [p,Nat.mod_eq_of_lt (by omega : x%d+d<d*2)]
    split_ifs <;> omega
  · rw [p,Nat.add_assoc,←Nat.mul_two,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : x%d < d*2)]
    split_ifs <;> omega

theorem account_one (k b z n : ℕ) :
    yes k (b+1) z n + yes k (b+1) z (2^(k.log2+b)+n) =
      (if ways n k%2^b=z%2^b ∧ response (2^k.log2) n k%2=1 then 1 else 0) +
      2*(if response (2^k.log2) n k%2=0 ∧ ways n k%2^(b+1)=z%2^(b+1) then 1 else 0) := by
  unfold yes
  rw [Nat.add_comm (2^_) n,second_choice]
  rcases Nat.mod_two_eq_zero_or_one (response (2^k.log2) n k) with h|h
  · simp [h];split <;> decide
  · simp only [h,Nat.mul_one,one_ne_zero,false_and,ite_false,Nat.mul_zero,Nat.add_zero,and_true]
    rw [pow_succ]
    exact opposite_bits _ _ _ (Nat.two_pow_pos _)

theorem account (k b z : ℕ) : (rows k (b+1) z).card = mixed k b z + 2*locked k b z := by
  rw [mixed,locked,rows,rows,filter_filter,card_filter,card_filter,card_filter,
    Finset.mul_sum,←sum_add_distrib]
  change (∑ n ∈ range (2^(k.log2+(b+1))), yes k (b+1) z n) = _
  rw [←Nat.add_assoc k.log2,pow_succ _ (k.log2+b),mul_two,sum_range_add,←sum_add_distrib]
  exact sum_congr rfl (fun n _ => account_one k b z n)

theorem child_formula (k b z : ℕ) (hk : 0<k) (pos : 0<b) :
    (rows k (b+1) z).card = 2^zeros (k.log2+1) k + 2*locked k b z := by
  rw [account,mixed_formula _ _ _ hk pos]

theorem locked_total (k b y : ℕ) (hk : 0<k) (pos : 0<b) (lt : y<2^b) :
    (rows k b y).card = 2^zeros (k.log2+1) k + locked k b y + locked k b (y+2^b) := by
  have h := fork k b y lt
  rw [child_formula _ _ _ hk pos,child_formula _ _ _ hk pos] at h
  omega

end Window.Census
