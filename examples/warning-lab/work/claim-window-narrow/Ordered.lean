import TagSize
namespace Window.Narrow
open Window.K Window.Warning

theorem sorted_active {k : ℕ} (hk : 0<k) (d : ℕ) :
    (active k d).Pairwise (·<·) := by
  induction d with
  | zero => simp [active]
  | succ d ih =>
    rw [active,splitAt]
    apply List.Pairwise.filter
    refine List.pairwise_append.mpr ⟨ih,ih.map _ (fun _ _ h => Nat.add_lt_add_right h _),?_⟩
    intro x mem y hy
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hy
    have := active_lt hk mem
    omega

theorem sorted_report {k : ℕ} (hk : 0<k) (d : ℕ) :
    (report k d (full k d)).Pairwise (·<·) := by
  rw [report,full,List.filter_map,List.map_map]
  exact List.Pairwise.map _ (fun _ _ h => Nat.add_lt_add_right h _)
    ((sorted_active hk d).filter _)

theorem sorted_found {k : ℕ} (hk : 0<k) (d : ℕ) :
    (run k (sample k) d).found.Pairwise (·<·) := by
  induction d with
  | zero => simp [run]
  | succ d ih =>
    rw [run,next]
    dsimp only
    rw [here_full]
    refine List.pairwise_append.mpr ⟨ih,sorted_report hk d,?_⟩
    exact fun _ h _ e => ((found_exact hk _ _).mp h).1.trans_le
      ((report_exact hk _ _).mp e).1.1

theorem strictly_sorted {k : ℕ} (hk : 0<k) (d : ℕ) :
    (solve k d).Pairwise (·<·) :=
  sorted_found hk (d+1)

theorem no_repeat {k : ℕ} (hk : 0<k) (d : ℕ) :
    (solve k d).Nodup := (strictly_sorted hk d).nodup

theorem count_bound (k d : ℕ) :
    (run k (sample k) d).found.length≤work k d := by
  induction d with
  | zero => simp [work,run]
  | succ d ih =>
    simp only [run,next,List.length_append,here_full,work]
    apply Nat.add_le_add ih
    rw [report,List.length_map]
    exact (List.length_filter_le _ _).trans (by simp [full])

theorem hit_bound {k : ℕ} (hk : 0<k) (d : ℕ) :
    (solve k d).length ≤ k*(d+1) := (count_bound k (d+1)).trans (work_bound hk _)

end Window.Narrow
