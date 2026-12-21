import WindowPeriod
import Partners

/- The record at time k plus the literal suffix. This is exactly
   the information in both clocks observed together on one trajectory
   at every gap from k onward. Lists still run newest-first. -/
noncomputable section
namespace Watch
open GapWord Hidden Pattern Masks Finset

variable {n k : ℕ} {p q u v : Word}

def watches (k : ℕ) (μ : Tree) (w : Rates) :=
  ∀ (u : Word) r f, (∑ p ∈ fibre k r f, μ (u++p)) =
    ∑ p ∈ fibre k r f, weight w (u++p)

def log : Word → Word → List (ℕ × ℕ)
  | [],p => [clocks p]
  | e::u,p => clocks ((e::u)++p) :: log u p

theorem extend (l : p.length=q.length) (a : clocks p=clocks q) (u : Word) :
    clocks (u++p)=clocks (u++q) := by
  induction u with
  | nil => exact a
  | cons b u ih =>
    simp only [clocks,Prod.mk.injEq] at ih
    cases b <;> simp [clocks,last,changes,l,ih]

theorem log_head (p u : Word) : (log u p).head?=some (clocks (u++p)) := by
  cases u <;> rfl

theorem same_record (l : p.length=q.length) :
    log u p=log v q ↔ clocks p=clocks q ∧ u=v := by
  constructor
  · intro h
    induction u generalizing v with
    | nil =>
      cases v with
      | nil => simpa [log] using h
      | cons b v => cases v <;> simp [log] at h
    | cons b u ih =>
      cases v with
      | nil => cases u <;> simp [log] at h
      | cons c v =>
        rw [log,log,List.cons.injEq] at h
        obtain ⟨a,rfl⟩ := ih h.2
        have r : changes (u++p)=changes (u++q) := congrArg Prod.snd (extend l a u)
        have s := congrArg Prod.snd h.1
        refine ⟨a,?_⟩
        cases b <;> cases c <;> simp [clocks,changes,r] at s ⊢
  rintro ⟨a,rfl⟩
  induction u with
  | nil => simp [log,a]
  | cons b u ih => rw [log,log,ih,extend l a]

abbrev Tag := Word × (ℕ × ℕ)
def tag (m : ℕ) (p : Word) : Tag := (p.take m,clocks (p.drop m))

theorem identifies (u p : Word) : tag u.length (u++p)=(u,clocks p) := by
  rw [tag,List.take_left,List.drop_left]

theorem extend_same {m : ℕ} (l : p.length=q.length) (e : tag m p=tag m q) :
    clocks p=clocks q := by
  rw [tag,tag,Prod.mk.injEq] at e
  have a := extend (p:=p.drop m) (q:=q.drop m) (by simp [l]) e.2 (p.take m)
  rwa [List.take_append_drop,e.1,List.take_append_drop] at a

def block (n k : ℕ) (v : Tag) := (words n).filter (fun p => tag (n-k) p=v)

theorem inside {d : Tag} :
    p ∈ block n k d ↔ p.length=n ∧ tag (n-k) p=d := by
  simp [block,Masks.membership]

theorem block_eq (s : u.length+k=n) (r f : ℕ) :
    block n k (u,r,f)=(fibre k r f).image (u++·) := by
  have a : n-k=u.length := by omega
  ext p
  rw [inside,mem_image]
  constructor
  · rintro ⟨l,g⟩
    rw [tag,Prod.mk.injEq,clocks,Prod.mk.injEq] at g
    refine ⟨p.drop (n-k), (member _ _ _ _).mpr ⟨by rw [List.length_drop];omega,g.2⟩,?_⟩
    rw [← g.1,List.take_append_drop]
  rintro ⟨p,x,rfl⟩
  obtain ⟨l,j,b⟩ := (member _ _ _ _).mp x
  exact ⟨by rw [List.length_append,l,s],by rw [a,identifies,clocks,j,b]⟩

end Watch
