import Sixteen

/- Let both new forks vary. A lower bound survives even if the
   pre-reset histories are free and the masses are divisible. -/
noncomputable section
namespace ArmFloor
open GapWord Pattern Flow Hidden Earned Masks Finset Totals Packets Survivors
variable {μ : Tree} {w : Rates} {N D f : ℕ}

def target (n f : ℕ) :=
  if f=0 ∨ f=n then 1 else if f=1 then n-n/2 else 0

def floor (n : ℕ) := ∑ f∈range (n+1), target n f

def hits (μ : Tree) (n f : ℕ) := ∑ p ∈ byCount n f, hasPair μ p

theorem decompose (μ : Tree) (n : ℕ) :
    Survivors.count μ n = ∑ f∈range (n+1), hits μ n f := by
  have map : ∀ p∈words n, changes p ∈ range (n+1) := by
    intro p e
    have l := (count_le p).trans (in_range p)
    exact mem_range.mpr (Nat.lt_succ_of_le (l.trans_eq ((membership p n).mp e)))
  exact (sum_fiberwise_of_maps_to map (hasPair μ)).symm

theorem fixed (h : Shows μ w) (a : optimal w 0 N D) (p : Word) (l : p.length=N)
    (s : changes p=1) : D*hc μ p=1 ∧ D*ch μ p ≤ 2 := by
  have l' := count_le p
  obtain ⟨r,eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : GapWord.last p≠0)
  have one : ways (GapWord.last p) (changes p)=1 := by simp [eq,s,ways]
  constructor
  · rw [hc,unique_children h a.1.1 (false::p) one,weight,GapWord.last,List.length_cons,
      List.length_cons,l,Together.paid a]
  have upper : ch μ p ≤ μ (true::p) := by
    rw [h.fork (true::p)]
    exact le_add_of_nonneg_right (h.nonneg _)
  apply (mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg D)).trans_eq
  rw [unique_children h a.1.1 p one true,weight,GapWord.last,List.length_cons,l,
    Copies.table a (by omega) _ le_rfl]
  norm_num

theorem one (h : Shows μ w) (a : optimal w 0 N D) : N-N/2 ≤ hits μ N 1 := by
  have total : (∑ p∈byCount N 1, (D:ℝ)*ch μ p)=N := by
    rw [← mul_sum,ch_total h a,mul_sum]
    simp [Together.paid a,total_count]
  have cap : (N:ℝ) ≤ 2 * (hits μ N 1:ℝ) := by
    rw [← total,hits,Nat.cast_sum,mul_sum]
    refine sum_le_sum fun p e => ?_
    obtain ⟨l,s⟩ := (by_count _ _ _).mp e
    obtain ⟨x,y⟩ := fixed h a p l s
    have live : 0<hc μ p :=
      pos_of_mul_pos_right (by rw [x];norm_num : 0 < D * hc μ p) (Nat.cast_nonneg _)
    rw [hasPair,Together.on_both a h p l]
    by_cases q : 0<ch μ p
    · simpa [live,q] using y
    have z := le_antisymm (not_lt.mp q) (show 0≤ch μ p from h.nonneg _)
    simp [z]
  have q : N ≤ 2*hits μ N 1 := by exact_mod_cast cap
  omega

theorem row (h : Shows μ w) (a : optimal w 0 N D) (le : f≤N) :
    target N f ≤ hits μ N f := by
  unfold target
  split
  next e =>
    obtain ⟨p,l,_,i⟩ := Dyadic.witness _ le
    have z : TruePair.uniqueCount p := (Ends.extreme p).mpr (by rwa [l,i])
    have mem := (by_count _ _ _).mpr ⟨l,i⟩
    apply le_trans _ (single_le_sum (f:=hasPair μ) (fun _ _ => Nat.zero_le _) mem)
    have live := TruePair.required (w:=w) (D:=D) (by rwa [l]) h z
    rw [hasPair,ite_eq_left live]
  next =>
    split
    next e => subst f;exact one h a
    exact Nat.zero_le _

theorem lower (h : Shows μ w) (a : optimal w 0 N D) : floor N ≤ Survivors.count μ N := by
  rw [decompose]
  exact sum_le_sum fun _ l => row h a (Nat.le_of_lt_succ (mem_range.mp l))

theorem formula (n : ℕ) (l : 2≤n) : floor n=2+(n-n/2) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  rw [floor,sum_range_succ,sum_range_succ',sum_range_succ']
  have z : (∑ j ∈ range i, target (i+2) (j+1+1))=0 := by
    apply sum_eq_zero
    intro j e
    have := mem_range.mp e
    simp [target,show j ≠ i by omega]
  rw [z]
  have q : target (i+2) 1=i+2-(i+2)/2 := by
    rw [target,ite_eq_right (by omega : ¬ (1=0 ∨ 1=i+2)),ite_eq_left rfl]
  rw [q,show target (i+2) 0=1 by simp [target],
    show target (i+2) (i+2)=1 by simp [target]]
  simp only [Nat.succ_eq_add_one]
  omega

end ArmFloor
