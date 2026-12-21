import OnePlateau

noncomputable section
namespace Plateaus
open Online PrivateState OnePlateau

/- At public time i there are i+1 possible counts. Once i+1
   exceeds k, merge the block starting at p into a single state.
   Either next input preserves that merge. -/
def code (k p i j : ℕ) := if j ≤ p then j else max p (j - (i+1-k))

theorem bound {p k i j : ℕ} (pk : p<k) (ji : j ≤ i) :
    code k p i j < k := by
  unfold code
  split
  · omega
  · apply max_lt <;> omega

theorem same {k p i x y : ℕ} :
    code k p i x = code k p i y ↔
    x=y ∨ (p≤x ∧ x≤p+(i+1-k) ∧ p≤y ∧ y≤p+(i+1-k)) := by
  simp only [code, max_def]
  split_ifs <;> omega

def compress (k p : ℕ) (pk : p < k) (h : History) : Fin k :=
  ⟨code k p h.length (hits h),bound pk (hits_bound h)⟩

theorem realizes {p k : ℕ} (pk : p < k) (w : Profile) (n : ℕ) :
    consistent n (profile n k p w) (compress k p pk) := by
  intro h g t l r b
  have eq := congrArg Fin.val r
  change code k p h.length (hits h) = code k p g.length (hits g) at eq
  rw [← t] at eq
  obtain e|⟨u,v,x,y⟩ := same.mp eq
  · constructor
    · rw [pay,pay,e]
    · apply Fin.ext
      change code _ _ _ _ = code _ _ _ _
      cases b <;> simp [t,e,true_hits,pass_hits]
  · constructor
    · have a : p ≤ hits h ∧ hits h ≤ p + (n-k) := by omega
      have d : p ≤ hits g ∧ hits g ≤ p + (n-k) := by omega
      simp [pay,OnePlateau.increment,OnePlateau.marginal,a,d]
    · apply Fin.ext
      change code k p (h++[b]).length (hits (h++[b])) =
        code k p (g++[b]).length (hits (g++[b]))
      rw [List.length_append,List.length_append,← t,same]
      cases b
      · rw [pass_hits,pass_hits]
        right; simp only [List.length_cons,List.length_nil];omega
      · rw [true_hits,true_hits]
        simp only [List.length_cons,List.length_nil]
        by_cases m : h.length+1≤k
        · left;omega
        · right;omega

theorem funded {p k n : ℕ} {w : Profile} (pk : p<k) (kn : k≤n)
    (ok : ∀ i, i<n → 0 ≤ w i) : realizable n k w (profile n k p w) := by
  refine ⟨(local_iff _ _ _).mpr ⟨rfl,?_⟩,⟨_,realizes pk w n⟩⟩
  intro i l
  rw [OnePlateau.increment,OnePlateau.marginal]
  have low (j : ℕ) (e : j<n) : 0 ≤ allowance n w j :=
    (suffix w e).mpr (fun s _ t => ok s t)
  split
  · rename_i test
    exact ⟨low p (by omega),nondecreasing w test.1 l⟩
  · exact ⟨low i l,le_rfl⟩

/-- Exact finite reduction for a family of simultaneous lower demands.
    The same controller must meet the targets at all event counts. -/
theorem criterion {k n : ℕ} {w : Profile} (kn : k≤n) (ok : ∀ i, i<n → 0 ≤ w i)
    (demand : Profile) :
    (∃ F, realizable n k w F ∧ ∀ j, j≤n → demand j ≤ F j) ↔
    ∃ p, p<k ∧ ∀ j, j≤n → demand j ≤ profile n k p w j := by
  constructor
  · rintro ⟨F,h,f⟩
    obtain ⟨p,pk,g⟩ := dominates kn h
    exact ⟨p,pk,fun j e => (f j e).trans (g j e)⟩
  · rintro ⟨p,pk,g⟩
    exact ⟨_,funded pk kn ok,g⟩

/-- For a nondecreasing allowance sequence the unmodified optimum
    fits exactly when it already contains a sufficiently long plateau. -/
theorem no_loss {k n : ℕ} {w : Profile} (kn : k ≤ n) (ok : ∀ i, i<n → 0 ≤ w i) :
    realizable n k w (optimum n w) ↔
      ∃ p, p<k ∧ ∀ i, p ≤ i → i ≤ p+(n-k) → allowance n w i = allowance n w p := by
  constructor
  · intro h
    obtain ⟨p,pk,c⟩ := comparison kn h
    refine ⟨p,pk,fun i l u => ?_⟩
    have price := c i (by omega)
    rw [Online.increment,OnePlateau.marginal,ite_eq_left ⟨l,u⟩] at price
    exact le_antisymm price (nondecreasing w l (by omega))
  · rintro ⟨p,pk,h⟩
    have eq : profile n k p w = optimum n w := by
      funext i
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [profile,optimum,ih,OnePlateau.marginal]
        split
        · rename_i e
          rw [h i e.1 e.2]
        · rfl
    exact eq ▸ funded pk kn ok

end Plateaus
