import CountBoth
namespace Window.Roots
open Window.Settling Window.Slots Window.Warning Window.Rung Window.Census Polynomial Finset

-- Use the branch count only under an explicit successful computation.
-- Nothing in this test infers that the tree always succeeds.
def Certificate (k B r : ℕ) :=
  (forest k B 0).isSome=true ∧ (seeds k B).length=r

instance (k B r : ℕ) : Decidable (Certificate k B r) := by
  unfold Certificate
  infer_instance

theorem Certificate.equal {k B r : ℕ} (h : Certificate k B r) (hk : 0<k) :
    (places k).card=r := by
  obtain ⟨c,ok⟩ := Option.isSome_iff_exists.mp h.1
  exact (exact_count hk ok).symm.trans h.2

theorem Certificate.discriminant {k B r : ℕ} (h : Certificate k B r) (hk : 0<k) :
    Pattern k r := by
  obtain ⟨c,ok⟩ := Option.isSome_iff_exists.mp h.1
  rw [←h.2]
  exact forest_pattern hk ok

theorem Certificate.square_iff {k B r : ℕ} (h : Certificate k B r) (hk : 0<k)
    (close : k ≤ r+2) : square k ↔ r=k := by
  rcases h.discriminant hk with ⟨e,a⟩|⟨e,a⟩|small
  · exact iff_of_true a e
  · exact iff_of_false a (by omega)
  · omega

theorem Certificate.tail_count {k B r : ℕ} (h : Certificate k B r) (hk : 16≤k)
    (s : Finset ℕ) (hits : ∀ n∈s, budget k≤n.log2 ∧ Extra n k) : s.card ≤ r :=
  (tail_injects hk s hits).trans_eq (h.equal (by omega))

theorem no_one_missing {k B r : ℕ} (hk : 0<k) (h : Certificate k B r) : r+1≠k := by
  rcases h.discriminant hk with ⟨e,_⟩|⟨e,_⟩|few <;> omega

-- At the proved depth, failure itself rules out a late hit.
-- This does not apply to a failed probe below the stated depth.
theorem failure_excludes {k : ℕ} (hk : 2≤k)
    (fail : forest k (Window.Roots.deadline k) 0=none) (n : ℕ)
    (large : threshold k≤n.log2) : ¬ Extra n k := by
  intro hit
  obtain ⟨c,e⟩ := forced_success hk hit large
  rw [fail] at e
  contradiction


def probeBranches (k B : ℕ) : Option ℕ :=
  if (forest k B 0).isSome then some (seeds k B).length else none

-- A shallow attempt is optional. Fall back to the forced depth.
-- Returning zero here bounds the tail, not the total number of roots.
def safeCap (k B : ℕ) :=
  match probeBranches k B with
  | some n => n
  | none => (probeBranches k (Window.Roots.deadline k)).getD 0


theorem probe_iff (k B r : ℕ) : probeBranches k B=some r ↔ Certificate k B r := by
  unfold probeBranches Certificate
  cases forest k B 0 <;> simp

theorem cap_spec (k B : ℕ) :
    (∃ b, Certificate k b (safeCap k B)) ∨
    (safeCap k B=0 ∧ Window.Census.forest k (Window.Roots.deadline k) 0=none) := by
  unfold safeCap
  cases e : probeBranches k B with
  | some r => exact Or.inl ⟨B,(probe_iff _ _ _).mp e⟩
  | none =>
    simp only
    cases ok : probeBranches k (Window.Roots.deadline k) with
    | some r => exact Or.inl ⟨_,(probe_iff _ _ _).mp ok⟩
    | none =>
      refine Or.inr ⟨rfl,?_⟩
      unfold probeBranches at ok
      cases e : Window.Census.forest k (Window.Roots.deadline k) 0
      · rfl
      · simp [e] at ok

theorem cap_invariant {k n : ℕ} (hk : 2≤k) (hit : Extra n k)
    (large : threshold k≤n.log2) (B : ℕ) : safeCap k B = (places k).card := by
  rcases cap_spec k B with ⟨_,cert⟩|⟨_,fail⟩
  · exact (cert.equal (by omega)).symm
  · exact (failure_excludes hk fail n large hit).elim

theorem cap_range {k : ℕ} (hk : 2≤k) (B : ℕ) :
    safeCap k B = k ∨ safeCap k B + 2 ≤ k := by
  rcases cap_spec k B with ⟨_,cert⟩|⟨e,_⟩
  · rcases cert.discriminant (by omega) with ⟨a,_⟩|⟨a,_⟩|a <;> omega
  · omega

end Window.Roots
