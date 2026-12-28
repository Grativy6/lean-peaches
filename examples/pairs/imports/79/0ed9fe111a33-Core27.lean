import Delivered
namespace Window.Rivals

variable {p q : List ℕ}

def sound (q : List ℕ) := q.sublists.all (fun u =>
  decide (6≤u.length → 444014 ≤ stride u))

theorem strong (s : sound q=true) (ok : legal q) (nd : q.Nodup)
    (len : q.length=9) (has : q ⊆ p) : decodes p := by
  rw [recover]
  intro b u v x y hx hy h
  let a := keep q [b,u,v]
  have sub : a.Sublist q := List.filter_sublist
  have l := keep_length nd [b,u,v]
  have k : 6≤a.length := by
    rw [len,show [b,u,v].length=3 by rfl] at l
    unfold a
    omega
  have bill : 444014≤stride a := of_decide_eq_true
    (List.all_eq_true.mp s a (List.mem_sublists.mpr sub)) k
  have h' : valid a := fun i hi => legal_pool _ (ok (sub.subset hi))
  apply (uniform_price h').mpr bill x y hx hy
  exact fun _ hi => h _ (keep_subset has _ hi)

set_option maxRecDepth 10000
set_option maxHeartbeats 8500000

theorem left_sound : sound left=true := by decide +kernel
theorem right_sound : sound right=true := by decide +kernel

theorem cover_ok (h : covers p) : decodes p := by
  have a : legal left := by unfold legal;decide +kernel
  have b : legal right := by unfold legal;decide +kernel
  rcases h with h|h
  · exact strong left_sound a (by decide) rfl h
  · exact strong right_sound b (by decide) rfl h

theorem demand (ok : legal p) (h : identifies p) (b u v : ℕ) (g : List ℕ)
    (bad : stride (keep pool ([b,u,v]++g))<397594) : ∃ i∈g,i∈p := by
  by_contra! denied
  let a := keep pool ([b,u,v]++g)
  have sub : keep p [b,u,v] ⊆ a := by
    intro i hi
    obtain ⟨x,y⟩ := List.mem_filter.mp hi
    refine List.mem_filter.mpr ⟨ok x,decide_eq_true ?_⟩
    rw [List.mem_append]
    exact not_or.mpr ⟨of_decide_eq_true y,fun m => denied i m x⟩
  have k : only a := fun x hx z => (recover_actual p).mp h b u v x hx fun _ j => z _ (sub j)
  have hv : valid a := fun i m => legal_pool _ (List.mem_filter.mp m).1
  exact (not_le.mpr bad) ((actual_price hv).mp k)

theorem necessary (ok : legal p) (h : identifies p) : covers p := by
  have h22 := demand ok h 23 29 31 [22,33] (by decide +kernel)
  have h23 := demand ok h 29 31 25 [23] (by decide +kernel)
  have h25 := demand ok h 23 29 31 [25] (by decide +kernel)
  have h26 := demand ok h 23 29 31 [26] (by decide +kernel)
  have h27 := demand ok h 23 29 31 [27] (by decide +kernel)
  have h29 := demand ok h 23 31 25 [29] (by decide +kernel)
  have h31 := demand ok h 23 29 25 [31] (by decide +kernel)
  have h32 := demand ok h 23 29 31 [32] (by decide +kernel)
  have h34 := demand ok h 23 29 31 [34] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,
    exists_eq_left] at h22 h23 h25 h26 h27 h29 h31 h32 h34
  rcases h22 with x|x
  · left
    simp only [left,List.cons_subset,List.nil_subset,and_true]
    tauto
  · right
    simp only [right,List.cons_subset,List.nil_subset,and_true]
    tauto

theorem criterion (ok : legal p) : decodes p ↔ covers p :=
  ⟨fun h => necessary ok (implied p h),cover_ok⟩

theorem criterion_actual (ok : legal p) : identifies p ↔ covers p :=
  ⟨necessary ok,fun h => implied p (cover_ok h)⟩

theorem price (ok : legal p) (h : identifies p) : 9≤p.length := by
  rcases necessary ok h with a|b
  · exact List.Nodup.length_le_of_subset (by decide : left.Nodup) a
  · exact List.Nodup.length_le_of_subset (by decide : right.Nodup) b

theorem lower : decodes left ∧ decodes right := by
  exact ⟨cover_ok (Or.inl (fun _ h => h)),cover_ok (Or.inr (fun _ h => h))⟩

theorem without_last (p : List ℕ) (ok : legal p) (no : 34∉p) : ¬identifies p := by
  intro h
  rcases necessary ok h with a|b
  · exact no (a (by decide))
  · exact no (b (by decide))

end Window.Rivals
