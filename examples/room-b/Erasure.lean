import Earned

/- At reset, the observer keeps b+1 change dates and the count.
   Before the next gap it can ask whether appending a change would
   erase a distinction between two currently different displays.
   The question uses possible binary continuations of one past.
   When all rows have positive weight, all of them really occur. -/
noncomputable section
namespace Erasure
open Pattern Flow Moving Reserve GapWord Loss Report Earned
variable {w : Rates} {N b n j : ℕ}

def risk (b N n : ℕ) :=
  ∃ p u v : Word, p.length=N ∧ (u++p).length=n ∧ (v++p).length=n ∧
    ¬agrees (b+1) (u++p) (v++p) ∧
    agrees (b+1) (true::(u++p)) (true::(v++p))

theorem earliest (h : risk b N n) : N+b+2 ≤ n := by
  obtain ⟨p,u,v,e,i,j,d,g⟩ := h
  have apart : true::u ≠ true::v := by
    intro eq
    have z := (List.cons.inj eq).2
    apply d
    rw [z]
    exact ⟨rfl,rfl⟩
  have len : (true::u).length = (true::v).length := by
    simp only [List.length_append] at i j
    simp only [List.length_cons]
    omega
  have x := (forced (p:=p) len apart g).1
  simp only [List.length_cons,List.length_append] at x i
  omega

theorem now (b N : ℕ) : risk b N (N+b+2) := by
  let p := List.replicate N false
  have len (e) : (swap b e ++ p).length=N+b+2 := by
    rw [List.length_append,Futures.length]
    simp only [p,List.length_replicate]
    omega
  refine ⟨p,_,_,List.length_replicate,len true,len false,?_,?_⟩
  · intro old
    have l : (swap b true).length=(swap b false).length := by rw [Futures.length,Futures.length]
    have g := (forced l (Futures.distinct b) old).1
    rw [Futures.length] at g
    omega
  simpa only [swap,List.replicate_succ,List.cons_append] using Futures.agree p (b+1)

def full (w : Rates) (n : ℕ) := ∀ i, i≤n → 0<w n i

/-- An admissible controller keeps both continuations alive before
    risk, and makes the largest possible release on risk. -/
def controller (w : Rates) (b N : ℕ) :=
  Law w ∧ full w N ∧ ∀ n, N≤n → full w n →
    (¬risk b N n → full w (n+1)) ∧
    (risk b N n → ∀ j, light w n j → w (n+1) (n+1)=w n j)

/-- A fully specified policy. Away from risk, divide the lightest
    weight equally. Once the lightest weight vanishes, stay still. -/
def balanced (w : Rates) (b N : ℕ) :=
  Law w ∧ full w N ∧ ∀ n, N≤n → ∀ j, light w n j →
    (¬risk b N n → w (n+1) (n+1)=w n j/2) ∧
    (risk b N n → w (n+1) (n+1)=w n j)

theorem controls (h : balanced w b N) : controller w b N := by
  refine ⟨h.1,h.2.1,fun t l pos => ⟨fun no i le => ?_,fun yes j m => (h.2.2 _ l _ m).2 yes⟩⟩
  obtain ⟨j,m⟩ := light_exists w t
  have g := (h.2.2 t l j m).1 no
  have p := pos j m.1
  rcases eq_or_lt_of_le le with e|lt
  · rw [e]
    linarith only [g,p]
  have old : i≤t := by omega
  linarith only [Flow.split h.1 t i old,m.2 i old,g,p]

theorem alive (h : controller w b N) (lo : N≤n) (hi : n≤N+b+2) : full w n := by
  induction n,lo using Nat.le_induction with
  | base => exact h.2.1
  | succ n l ih =>
    exact (h.2.2 n l (ih (by omega))).1 fun u => by have := earliest u;omega

theorem stop (h : controller w b N) : stops w (N+b+3) := by
  let t := N+b+2
  have a : N≤t := by unfold t;omega
  have openNow : full w t := alive h a le_rfl
  obtain ⟨j,m⟩ := light_exists w t
  have move := (h.2.2 t a openNow).2 (now b N) j m
  have empty : w (t+1) j = 0 := by linarith only [Flow.split h.1 t j m.1,move]
  refine ⟨by omega,move.symm ▸ openNow j m.1,?_⟩
  intro k l
  have atK : w k j=0 :=
    (Endpoints.freeze h.1 (m.1.trans (Nat.le_succ _)) empty l (m.1.trans (Nat.le_succ _))).trans empty
  have le : j≤k := m.1.trans (le_trans (Nat.le_succ _) l)
  linarith only [h.1.nonneg (k+1) (k+1) le_rfl, h.1.nonneg (k+1) j (by omega),Flow.split h.1 k j le,atK]

end Erasure
