import Identification
namespace Window.Delay

-- Four alternate panels, each legal, none a permutation of the winner.
def alternates : List (List Clock) :=
  [[⟨19,18⟩,⟨37,36⟩,⟨61,60⟩],
   [⟨19,18⟩,⟨29,28⟩,⟨67,66⟩],
   [⟨19,18⟩,⟨41,20⟩,⟨67,66⟩],
   [⟨19,18⟩,⟨59,58⟩,⟨67,66⟩]]

theorem replacements :
    (∀ cs∈alternates, cs.length=3 ∧ Checked 17 cs ∧ ¬cs.Perm three) ∧
    ∀ n∈sampleRows, ∀ m∈sampleRows, ∃ cs∈alternates,
      reject 17 n cs=true ∧ reject 17 m cs=true := by decide +kernel

def Identifies (rows : List ℕ) : Prop :=
  rows ⊆ sampleRows ∧
    ∀ cs, List.length cs=3 → Checked 17 cs →
      (∀ n∈rows, reject 17 n cs=true) → cs.Perm three

theorem three_rows : Identifies [38,47,142] := by
  refine ⟨?_,fun cs l ok works =>
    forced l ok ⟨works _ (by simp),works _ (by simp),works _ (by simp)⟩⟩
  intro n h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;> decide

theorem two_miss {n m : ℕ} (a : n∈sampleRows) (b : m∈sampleRows) :
    ¬Identifies [n,m] := by
  obtain ⟨cs,w,u,v⟩ := replacements.2 n a m b
  obtain ⟨l,h,bad⟩ := replacements.1 _ w
  intro yes
  apply bad
  apply yes.2 _ l h
  intro t mt
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mt
  rcases mt with rfl|rfl <;> assumption

theorem need_three {rows : List ℕ} (h : Identifies rows) : 3≤rows.length := by
  have step (n m : ℕ) (a : n∈sampleRows) (b : m∈sampleRows) (s : rows ⊆ [n,m]) : False :=
    two_miss a b ⟨by
      intro i mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> assumption,
      fun cs l ok f => h.2 cs l ok (fun x hx => f _ (s hx))⟩
  rcases rows with _|⟨n,_|⟨m,_|⟨a,t⟩⟩⟩
  · exact (step 38 38 (by decide) (by decide) (by simp)).elim
  · have u := h.1 (by simp : n∈[n])
    exact (step n n u u (by simp)).elim
  · exact (step n m (h.1 (by simp)) (h.1 (by simp)) (by simp)).elim
  · simp

theorem identification_price (b : ℕ) :
    (∃ rows, Identifies rows ∧ rows.length≤b) ↔ 3≤b :=
  ⟨fun ⟨_,h,l⟩ => (need_three h).trans l,fun l => ⟨_,three_rows,l⟩⟩

end Window.Delay
