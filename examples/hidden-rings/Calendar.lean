import Recording

/- A larger memory. The current report includes the count and
   the last b change dates. Subsequent flags can all be retained.
   We ask which such records completely determine their input. -/
noncomputable section
namespace Calendar
open GapWord Finset
variable {p q : Word} {a b : ℕ}

theorem size (p : Word) : (dates p).length=changes p := by
  induction p with
  | nil => rfl
  | cons e p ih => cases e <;> simp [dates,changes,ih]

theorem bound (p : Word) (j : ℕ) (m : j ∈ dates p) : j≤p.length := by
  induction p with
  | nil => simp [dates] at m
  | cons e p ih =>
    cases e
    · exact (ih m).trans (Nat.le_succ _)
    change j ∈ (p.length+1)::dates p at m
    rcases List.mem_cons.mp m with g|g
    · exact g.le
    exact (ih g).trans (Nat.le_succ _)

theorem newest (e : Bool) (p : Word) :
    (p.length+1 ∈ dates (e::p)) ↔ e=true := by
  have u : p.length+1 ∉ dates p := fun g => (Nat.lt_irrefl _) (bound p _ g)
  cases e <;> simp [dates,u]

theorem complete (l : p.length=q.length) (e : dates p=dates q) : p=q := by
  induction p generalizing q with
  | nil => simpa using l.symm
  | cons a p ih =>
    cases q with
    | nil => simp at l
    | cons b q =>
      simp only [List.length_cons,Nat.succ.injEq] at l
      have u := newest a p
      rw [e,l,newest] at u
      have v : a=b := by cases a <;> cases b <;> simp_all
      subst b
      cases a <;> simp [dates,l] at e <;> rw [ih l e]

theorem identified (l : p.length=q.length) (e : agrees b p q)
    (low : changes p≤b) : p=q := by
  have z := e.2
  rw [List.take_of_length_le (by rw [size];exact low : (dates p).length≤b),
      List.take_of_length_le (by rw [size,← e.1];exact low : (dates q).length≤b)] at z
  exact complete l z

theorem earlier (s : agrees a p q) (r : b≤a) : agrees b p q := by
  have h := congrArg (List.take b) s.2
  exact ⟨s.1,by simpa only [List.take_take,min_eq_left r] using h⟩

theorem more (l : p.length=q.length) (e : agrees a p q)
    (u : Word) (room : b≤a+changes u) :
    agrees b (u++p) (u++q) := by
  induction u generalizing b with
  | nil => exact earlier e (by simpa [changes] using room)
  | cons c u ih =>
    rw [List.cons_append,List.cons_append]
    cases c
    · simpa only [agrees,changes,dates] using ih room
    have g := ih (show b-1≤a+changes u by rw [changes] at room;omega)
    refine ⟨by rw [changes,changes,g.1],?_⟩
    cases b with
    | zero => rfl
    | succ b =>
      simp only [dates,List.take_succ_cons,List.length_append,l]
      rw [show (dates (u++p)).take b=(dates (u++q)).take b from g.2]

/-- The later flags, the current count and the b most recent dates. -/
abbrev Key := Word × ℕ × List ℕ

def display (b : ℕ) (p : Word) := (changes p,(dates p).take b)

def record (b m : ℕ) (p : Word) : Key := (p.take m,display b (p.drop m))

theorem records {m} :
    record b m p=record b m q ↔ p.take m=q.take m ∧ agrees b (p.drop m) (q.drop m) := by
  simp [record,display,agrees]

theorem same {m} (l : p.length=q.length) (e : record (b+1) m p=record (b+1) m q) :
    clocks p=clocks q := by
  obtain ⟨u,v⟩ := records.mp e
  exact Watch.extend_same (m:=m) l (Prod.ext u ((one_date _ _).mp (earlier v (by omega))))

end Calendar
