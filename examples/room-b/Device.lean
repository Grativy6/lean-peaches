import Copies

/- An autonomous implementation from the reset onward. A machine
   samples once per gap. Its two transitions may differ. There is
   no input giving the time since reset. The external start mark
   is required only to state and check agreement with the past. -/
noncomputable section
namespace Device
open Pattern Flow GapWord Earned Memory
variable {S : Type} {w : Rates} {N b D : ℕ}

structure Box (S : Type) where
  init : S
  output : S → ℕ × ℕ → ℝ
  bound : ∀ s r, 0 ≤ output s r ∧ output s r ≤ 1
  advance : S → Bool → S

/-- A box tracing the entire occupied tree from the reset. Its
    state starts at init on every observed history of length N. -/
def run (m : Box S) : Word → S
  | [] => m.init
  | a::u => m.advance (run m u) a

def realizes (m : Box S) (w : Rates) (N : ℕ) :=
  ∀ p : Word, p.length=N → ∀ u : Word,
    weight w (true :: (u++p)) = m.output (run m u) (clocks (u++p)) * weight w (u++p)

def quietView (m : Box S) : Machine S where
  start s := s=m.init
  hold s v := v=m.advance s false ∧ m.output s (0,0) < 1
  fire s := 0 < m.output s (0,0)

def stage (m : Box S) (i : ℕ) : S := run m (List.replicate i false)

theorem alone (n : ℕ) : clocks (List.replicate n false) = (0,0) := by
  simpa [clocks,GapWord.last,changes] using Stationary.holds n []

theorem quietRate {m : Box S} (e : realizes m w N) (i : ℕ) :
    w (N+i+1) (N+i+1) = m.output (stage m i) (0,0) * w (N+i) 0 := by
  have g := e _ (List.length_replicate (n:=N) (a:=false)) (List.replicate i false)
  have z : List.replicate i false ++ List.replicate N false = List.replicate (N+i) false := by
    rw [Nat.add_comm,List.replicate_add]
  have p : GapWord.last (List.replicate (N+i) false)=0 := congrArg Prod.fst (alone _)
  rw [z,alone,weight,weight,GapWord.last,List.length_cons,List.length_replicate,p] at g
  exact g

theorem quietHolds {m : Box S} (a : Law w) (e : realizes m w N) (i : ℕ) :
    0<w (N+(i+1)) 0 ↔ 0<w (N+i) 0 ∧ m.output (stage m i) (0,0)<1 := by
  rw [← add_assoc]
  have term := Flow.split a (N+i) 0 (Nat.zero_le _)
  rw [quietRate e] at term
  constructor
  · intro pos
    have base := pos.trans_le (old_shrinks a (Nat.zero_le (N+i)))
    refine ⟨base,?_⟩
    exact (mul_lt_mul_iff_left₀ base).mp (by linarith only [term,pos])
  rintro ⟨p,l⟩
  linarith only [term,mul_lt_mul_of_pos_right l p]

theorem subset {m : Box S} (a : Law w) (e : realizes m w N) (q : 0<w N 0)
    (i : ℕ) (s : S) :
    reach (quietView m) i s ↔ 0<w (N+i) 0 ∧ s=stage m i := by
  induction i generalizing s with
  | zero => simp [q,stage,run,reach,quietView]
  | succ i ih =>
    rw [quietHolds a e,show stage m (i+1)=m.advance (stage m i) false by
      simp [stage,List.replicate_succ,run]]
    constructor
    · rintro ⟨v,h,eq,u⟩
      obtain ⟨l,rfl⟩ := (ih v).mp h
      exact ⟨⟨l,u⟩,eq⟩
    rintro ⟨⟨l,u⟩,rfl⟩
    exact ⟨_,(ih _).mpr ⟨l,rfl⟩,rfl,u⟩

theorem follows_quiet {m : Box S} (a : Law w) (e : realizes m w N) (q : 0<w N 0) :
    follows (quietView m) w N := by
  constructor
  · intro i
    simp only [subset a e q]
    exact ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨_,h,rfl⟩⟩
  intro i
  rw [quietRate e]
  constructor
  · rintro ⟨s,h,p⟩
    obtain ⟨g,rfl⟩ := (subset a e q i s).mp h
    exact mul_pos p g
  intro t
  have p := pos_of_mul_pos_left t (a.nonneg _ 0 (Nat.zero_le (N+i)))
  have g := pos_of_mul_pos_right t (m.bound _ _).1
  exact ⟨_,(subset a e q i _).mpr ⟨g,rfl⟩,p⟩

theorem needed [Fintype S] (a : optimal w b N D) {m : Box S} (e : realizes m w N) :
    b+4 ≤ Fintype.card S := by
  have q := (ends a).2.2.1.trans_le (Moving.decreases a.1.1 (Nat.zero_le N) (by omega))
  exact required _ (follows_quiet a.1.1 e q) a

end Device
