import Marks

/-! A list is an available menu. Repeating a question requires another
copy. The reader chooses one unused occurrence and branches on the reply. -/
namespace MissingReply

variable {Q : Type} [DecidableEq Q] (ask : Test Q)

def win : ℕ → List Q → Stock → ℕ → Prop
  | 0, _, s, _ => resolved s
  | h+1, xs, s, e => resolved s ∨
    ∃ x ∈ xs, (0 < e → win h (xs.erase x) s (e-1)) ∧
      ∀ b, win h (xs.erase x) (revise s (ask x) b) e

omit [DecidableEq Q] in
theorem pivot {xs : List Q} {s : Stock} {e : ℕ}
    (fit : fits ask xs s e) (many : ¬resolved s) :
    ∃ x ∈ xs, ∀ b, total (revise s (ask x) b) + 1 ≤ total s := by
  obtain ⟨i,j,ne,a,b⟩ := two_live many
  have size := fit i j ne a b
  have pos : 0 < dist ask xs i j := by omega
  obtain ⟨x,h⟩ := List.length_pos_iff_exists_mem.mp pos
  obtain ⟨mem,err⟩ := List.mem_filter.mp h
  exact ⟨x,mem,spends a b (bne_iff_ne.mp err)⟩

theorem lower {xs : List Q} {s : Stock} {e h : ℕ} (ok : win ask h xs s e) :
    fits ask xs s e ∧ (resolved s ∨ total s + e ≤ h+1) := by
  induction h generalizing xs s e with
  | zero => exact ⟨finished ask ok _ _,Or.inl ok⟩
  | succ h ih =>
    rw [win] at ok
    by_cases done : resolved s
    · exact ⟨finished ask done _ _,Or.inl done⟩
    obtain ⟨x,mem,blank,bits⟩ := ok.resolve_left done
    constructor
    · rw [fits_perm ask s e (List.perm_cons_erase mem),fits_step]
      exact ⟨fun a => (ih (blank a)).1,fun b => (ih (bits b)).1⟩
    right
    by_cases er : 0 < e
    · have t := (ih (blank er)).2.resolve_left done
      omega
    obtain ⟨b,loss,last⟩ := keeps done (ask x)
    rcases (ih (bits b)).2 with lone|limit
    · have := last lone
      omega
    omega

theorem upper {xs : List Q} {s : Stock} {e h : ℕ} (fit : fits ask xs s e)
    (cap : resolved s ∨ total s + e ≤ h+1) : win ask h xs s e := by
  induction h generalizing xs s e with
  | zero =>
    rw [win]
    by_contra no
    have := two_marks no
    have := cap.resolve_left no
    omega
  | succ h ih =>
    rw [win]
    by_cases done : resolved s
    · exact Or.inl done
    obtain ⟨x,mem,drop⟩ := pivot ask fit done
    have max := cap.resolve_left done
    rw [fits_perm ask s e (List.perm_cons_erase mem),fits_step] at fit
    refine Or.inr ⟨x,mem,?_,?_⟩
    · intro er
      exact ih (fit.1 er) (Or.inr (by omega))
    intro b
    have := drop b
    exact ih (fit.2 b) (Or.inr (by omega))

theorem adaptive_iff (xs : List Q) (s : Stock) (e h : ℕ) :
    win ask h xs s e ↔ fits ask xs s e ∧ (resolved s ∨ total s + e ≤ h+1) :=
  ⟨lower ask,fun z => upper ask z.1 z.2⟩

#print axioms adaptive_iff
end MissingReply
