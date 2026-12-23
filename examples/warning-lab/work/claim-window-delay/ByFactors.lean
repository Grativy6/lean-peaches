import ShortList
namespace Window.Delay
open Window.Warning

-- Visit pairs of complementary factors, including both endpoints.
-- This route never needs branch degrees or a full-count power flag.
def pairList (M : ℕ) :=
  (List.range M.sqrt).flatMap fun i =>
    if i+1 ∣ M then [i+1,M/(i+1)] else []

theorem all_factors {n M : ℕ} (p : 0<M) (dv : n∣M) : n ∈ pairList M := by
  have np : 0<n := Nat.pos_of_dvd_of_pos dv p
  have eq := Nat.div_mul_cancel dv
  have q : 0<M/n := Nat.div_pos (Nat.le_of_dvd p dv) np
  apply List.mem_flatMap.mpr
  rcases le_or_gt n M.sqrt with h|h
  · refine ⟨n-1,List.mem_range.mpr (by omega),?_⟩
    rw [Nat.sub_add_cancel np,ite_eq_left dv]
    simp
  have l : M/n ≤ M.sqrt := by
    apply Nat.le_sqrt.mpr
    have t : M/n<n := lt_of_not_ge (fun ge =>
      (Nat.sqrt_lt.mp h).not_ge ((Nat.mul_le_mul_right n ge).trans_eq eq))
    exact (Nat.mul_le_mul_left _ t.le).trans_eq eq
  have d : M/n ∣ M := ⟨n,eq.symm⟩
  refine ⟨M/n-1,List.mem_range.mpr (by omega),?_⟩
  rw [Nat.sub_add_cancel q,ite_eq_left d,Nat.div_eq_of_eq_mul_right q eq.symm]
  simp

theorem sound_factors {n M : ℕ} (mem : n ∈ pairList M) : n ∣ M := by
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp mem
  split at h
  · rename_i d
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact d
    · exact ⟨i+1,(Nat.div_mul_cancel d).symm⟩
  · contradiction

def remains (k : ℕ) (cs : List Clock) (M : ℕ) :=
  ((pairList M).map (·-1)).filter fun n => decide (2*k+1<n) && !reject k n cs

theorem covered {k M : ℕ} (lo : 3≤k) (odd : Odd k) (eq : Window.Block.stop (k/2)=M)
    {cs : List Clock} (valid : Checked k cs) (n : ℕ) (hit : Extra n k) (late : 2*k+1<n) :
    n ∈ remains k cs M := by
  have v := safe (by omega : 0<k) late valid hit
  have div : n+1∣M := by
    obtain ⟨j,rfl⟩ := odd
    rw [←eq,show (2*j+1)/2=j by omega]
    exact Window.Block.tighter_divisor _ _ (by omega) hit
  have p : 0<M := eq ▸ Window.Block.stop_pos _
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,all_factors p div,Nat.add_sub_cancel _ _⟩,
    by simp [late,v]⟩

theorem by_factors {k M : ℕ} (lo : 3≤k) (odd : Odd k) (eq : Window.Block.stop (k/2)=M)
    {cs : List Clock} (valid : Checked k cs) (done : remains k cs M=[]) (n : ℕ) :
    Extra n k ↔ n=2*k+1 := by
  refine ⟨fun h => ?_,fun e => e.symm ▸ halfway k⟩
  rcases (lower_half _ _ h).eq_or_lt with e|l
  · exact e.symm
  · have m := covered lo odd eq valid n h l
    rw [done] at m
    contradiction

end Window.Delay
