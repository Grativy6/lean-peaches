import Fill

/- For an interior change count f, at least two and below N, the
   old date cells have exactly one singleton. Packing the left arm
   into half of each nonsingleton frees space for the entire right
   arm on disjoint histories, three cases per available history. -/
namespace Spaces
open GapWord Pattern Finset Masks Fill
variable {N f r : ℕ} {x : Word → ℕ}

def small (N : ℕ) (x : Word → ℕ) := ∀ r f : ℕ,
  (∑ p∈fibre N r f, x p)=(fibre N r f).card ∧ (∀ p∈fibre N r f, x p≤3) ∧
  2*(active (fibre N r f) x).card ≤ (fibre N r f).card +
    (if (fibre N r f).card=1 then 1 else 0)

theorem singleton (h : small N x) (p : Word) (l : p.length=N)
    (one : ways (GapWord.last p) (changes p)=1) : x p=1 := by
  have r := (in_range p).trans_eq l
  have e := (h (GapWord.last p) (changes p)).1
  obtain ⟨q,g⟩ := card_eq_one.mp ((number _ _ _ r).trans one)
  have t := (member _ _ _ _).mpr ⟨l,rfl,rfl⟩
  rw [g,mem_singleton] at t
  rw [g,card_singleton,sum_singleton] at e
  rwa [t]

theorem alone (h : small N x) (p : Word) (l : p.length=N)
    (edge : changes p=0 ∨ changes p=1 ∨ changes p=N) : x p=1 := by
  apply singleton h p l
  rcases edge with q|q|q
  · rw [(empty_count p).mp q]
    have eq := Device.alone p.length
    rw [show GapWord.last _=0 from congrArg Prod.fst eq,
      show changes _=0 from congrArg Prod.snd eq]
    rfl
  · have := count_le p
    obtain ⟨i,g⟩ := Nat.exists_eq_succ_of_ne_zero (show GapWord.last p≠0 by omega)
    simp [g,q,ways]
  have := count_le p
  have := in_range p
  rw [q,show GapWord.last p=N by omega]
  exact Pattern.diagonal _

theorem unique_date (f2 : 2≤f) (e : ways r f=1) : r=f := by
  cases r with
  | zero =>
    rw [absent (by omega : 0<f)] at e
    omega
  | succ r =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show f≠0 by omega)
    rw [ways,Nat.choose_eq_one_iff] at e
    omega

theorem left_sum (h : small N x) (f : ℕ) :
    (∑ p∈byCount N f,x p)=(byCount N f).card := by
  rw [Plan.partition,total_count,← Increment.mass]
  exact sum_congr rfl fun r l =>
    (h r f).1.trans (number _ _ _ (Nat.le_of_lt_succ (mem_range.mp l)))

theorem half (h : small N x) (f2 : 2≤f) (le : f≤N) :
    2*(active (byCount N f) x).card ≤ (byCount N f).card + 1 := by
  have sum : (active (byCount N f) x).card =
      ∑ r ∈ range (N+1), (active (fibre N r f) x).card := by
    have t := Plan.partition N f (fun p => if x p ≠ 0 then 1 else 0)
    simpa only [sum_boole,Nat.cast_id,active] using t
  rw [sum,mul_sum,total_count,← Increment.mass]
  have one : (∑ r∈range (N+1), if f=r then 1 else (0:ℕ))=1 := by
    rw [sum_ite_eq,ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le le))]
  rw [← congrArg ((∑ r∈range (N+1), ways r f) + ·) one]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro r e
  have t := (h r f).2.2
  rw [number _ _ _ (Nat.le_of_lt_succ (mem_range.mp e))] at t
  by_cases single : ways r f=1
  · have := unique_date f2 single
    rw [ite_eq_left this.symm]
    simpa [single] using t
  rw [ite_eq_right single] at t
  omega

theorem space (h : small N x) (f2 : 2≤f) (lt : f<N) :
    (byCount N f).card ≤ ((byCount N f) \ (active (byCount N f) x)).card * 3 := by
  have size : 3 ≤ (byCount N f).card := by
    rw [total_count]
    have q := Nat.choose_le_choose f (show f+1≤N by omega)
    rw [← Nat.choose_symm (show f≤f+1 by omega),show f+1-f=1 by omega,Nat.choose_one_right] at q
    omega
  have sub : active (byCount N f) x ⊆ byCount N f := filter_subset _ _
  rw [card_sdiff_of_subset sub]
  have := half h f2 lt.le
  omega

end Spaces
