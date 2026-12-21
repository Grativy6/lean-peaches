import TwoHolds

/- A frozen raw history has only its own units to spend. For a
   single-hold terminal word, every prefix of length at least two
   has already changed. The spare quiet unit is unavailable. -/
noncomputable section
namespace LockedPasts
open Pattern GapWord Hidden Finset TwoEnds TwoPaths ThinCell
variable {N k : ℕ} {w : Rates} {μ : Tree}

def fixed (k : ℕ) (μ : Tree) (w : Rates) :=
  ∀ p : Word, p.length≤k → μ p=weight w p

theorem descendant (h : Shows μ w) (u p : Word) : μ (u++p)≤μ p := by
  induction u with
  | nil => exact le_rfl
  | cons b u ih =>
    apply le_trans _ ih
    rw [h.fork (u++p)]
    cases b
    · exact le_add_of_nonneg_right (h.nonneg _)
    exact le_add_of_nonneg_left (h.nonneg _)

theorem packets (a : TwoEnds.present w (N+3) (capacity (N+3)))
    {q : Word} (l : q.length=k) (le : k≤N+3) (ne : last q≠0) :
    (capacity (N+3):ℝ)*weight w q=(↑(2^(N+3-k):ℕ):ℝ) := by
  have e : Single.population k (2^(N+3-k))=capacity (N+3) := by
    rw [Single.population,← pow_add,Nat.add_sub_of_le le,capacity]
  rw [weight,l,← e,Endpoints.earlier_plan a le ((in_range q).trans_eq l),
    Single.cases_at k _ 0 _ (by omega) rfl,ite_eq_right ne,add_zero]

theorem one (a : TwoEnds.present w (N+3) (capacity (N+3))) (h : Shows μ w)
    (g : fixed k μ w) (x : 2≤k) (y : k≤N+3) (p : Word) (m : p∈group N) :
    copies N μ p≤(↑(2^(N+3-k):ℕ):ℝ) := by
  obtain ⟨len,_,count⟩ := (Masks.member _ _ _ _).mp m
  let i := N+3-k
  let u := p.take i
  let q := p.drop i
  have v : q.length=k := by simp only [q,List.length_drop,len,i]; omega
  have r : last q≠0 := by
    have e : u++q=p := List.take_append_drop i p
    rw [← e,Loss.common_count] at count
    have j := (count_le u).trans (in_range u)
    have f : u.length≤i := List.length_take_le _ _
    have b := count_le q
    unfold i at f
    omega
  have t := descendant h (true::u) q
  rw [List.cons_append,show u++q=p from List.take_append_drop i p,g q v.le] at t
  rw [← packets a v y r]
  exact mul_le_mul_of_nonneg_left t (Nat.cast_nonneg _)

theorem capacity_bound (a : TwoEnds.present w (N+3) (capacity (N+3))) (h : Shows μ w)
    (g : fixed k μ w) (x : 2≤k) (y : k≤N+3) :
    N+1 ≤ ((supported N μ).card-1)*2^(N+3-k) := by
  have value := recent_fixed h a
  have ok : recent N ∈ supported N μ :=
    mem_filter.mpr ⟨recent_mem N,by rw [value];norm_num⟩
  have all : ∑ p∈supported N μ, copies N μ p=(N:ℝ)+2 := by
    rw [supported,sum_filter_of_ne]
    · exact total h a
    exact fun _ _ z => lt_of_le_of_ne (mul_nonneg (Nat.cast_nonneg _) (h.nonneg _)) (Ne.symm z)
  have bound := sum_le_card_nsmul ((supported N μ).erase (recent N)) (copies N μ)
    (↑(2^(N+3-k):ℕ):ℝ) (fun p m => one a h g x y _ (mem_filter.mp (mem_of_mem_erase m)).1)
  rw [card_erase_of_mem ok,nsmul_eq_mul] at bound
  rw [← add_sum_erase _ _ ok,value] at all
  have v : (N:ℝ)+1 ≤ (↑((supported N μ).card-1):ℝ)*(↑(2^(N+3-k):ℕ):ℝ) := by
    linarith
  exact_mod_cast v

theorem price (a : TwoEnds.present w 18 262145) (h : Shows μ w) :
    (fixed 16 μ w → 5≤(supported 15 μ).card) ∧
    (fixed 17 μ w → 9≤(supported 15 μ).card) ∧
    (fixed 18 μ w → 17≤(supported 15 μ).card) := by
  have v := fun k (f : fixed k μ w) x y => capacity_bound (N:=15) a h f x y
  refine ⟨fun t => ?_,fun t => ?_,fun t => ?_⟩
  · have := v _ t (by decide) (by decide)
    norm_num at this
    omega
  · have := v _ t (by decide) (by decide)
    norm_num at this
    omega
  have := v _ t (by decide) (by decide)
  norm_num at this
  omega

end LockedPasts
