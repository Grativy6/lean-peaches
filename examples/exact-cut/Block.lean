import Batches

/-! Between the two extremes, allow at most r batches. A whole batch
is sent before any answer from that batch is available. Reuse is allowed.
The continuation depends on the surviving explanation budgets and blanks. -/
namespace MissingReply

abbrev Goal := Stock → ℕ → Prop
def live (s : Stock) := 0 < s 0 ∧ 0 < s 1 ∧ 0 < s 2

variable {Q : Type} (ask : Test Q)

def block (K : Goal) : List Q → Goal
  | [], s, e => K s e
  | x::xs, s, e => (0 < e → block K xs s (e-1)) ∧
      ∀ b, block K xs (revise s (ask x) b) e

def plan : ℕ → ℕ → Goal
  | 0, _, s, _ => resolved s
  | r+1, h, s, e =>
    ∃ xs : List Q, xs.length ≤ h ∧ block ask (plan r (h-xs.length)) xs s e

theorem block_mono {P K : Goal} (xs : List Q) {s : Stock} {e : ℕ}
    (h : block ask P xs s e) (imp : ∀ a b, P a b → K a b) : block ask K xs s e := by
  induction xs generalizing s e with
  | nil => exact imp s e h
  | cons x xs ih =>
    rw [block] at h ⊢
    exact ⟨fun pos => ih (h.1 pos),fun b => ih (h.2 b)⟩

theorem block_both {P K : Goal} (xs : List Q) (s : Stock) (e : ℕ) :
    block ask (fun a b => P a b ∧ K a b) xs s e ↔
    block ask P xs s e ∧ block ask K xs s e := by
  induction xs generalizing s e with
  | nil => rfl
  | cons x xs ih =>
    simp only [block,ih,forall_and]
    tauto

theorem block_cap (h : ℕ) (xs : List Q) (s : Stock) (e : ℕ) :
    block ask (capacity ask h []) xs s e ↔ capacity ask h xs s e := by
  induction xs generalizing s e with
  | nil => rfl
  | cons x xs ih =>
    rw [block,capacity_step]
    simp only [ih]

theorem one_batch (h : ℕ) (s : Stock) (e : ℕ) :
    plan ask 1 h s e ↔ ∃ xs : List Q, xs.length ≤ h ∧ fits ask xs s e := by
  have closed (n : ℕ) : plan ask 0 n = capacity ask 0 [] := by
    funext a b
    exact propext (fits_empty ask a b).symm
  rw [plan]
  simp only [closed,block_cap,fits]

theorem bounded {h e : ℕ} {s : Stock} {xs : List Q} {P : Goal}
    (good : block ask P xs s e)
    (limit : ∀ u b, P u b → ¬resolved u → total u + b ≤ h+1)
    (many : ¬resolved s) : total s + e ≤ h + xs.length + 1 := by
  induction xs generalizing s e with
  | nil => exact limit s e good many
  | cons x xs ih =>
    rw [block] at good
    by_cases er : 0 < e
    · have := ih (good.1 er) many
      rw [List.length_cons]
      omega
    obtain ⟨b,loss,last⟩ := keeps many (ask x)
    by_cases ended : resolved (revise s (ask x) b)
    · have := last ended
      rw [List.length_cons]
      omega
    have := ih (good.2 b) ended
    rw [List.length_cons]
    omega

theorem plan_lower {r h e : ℕ} {s : Stock}
    (ok : plan ask r h s e) (many : ¬resolved s) : total s + e ≤ h+1 := by
  induction r generalizing h s e with
  | zero => exact (many ok).elim
  | succ r ih =>
    obtain ⟨xs,len,works⟩ := ok
    have bound := bounded ask (h:=h-xs.length) works (fun _ _ u v => ih u v) many
    omega

theorem after_cap {r h e : ℕ} {s : Stock} (ok : plan ask r h s e) :
    capacity ask h [] s e := by
  intro i j ne a b
  have op : ¬resolved s := fun done => ne (done i j a b)
  have size := plan_lower ask ok op
  have sub : s i + s j ≤ total s := by
    unfold total
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | simp
    all_goals omega
  omega

end MissingReply
