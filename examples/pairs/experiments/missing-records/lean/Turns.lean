import Monitor
namespace Clock
-- 0 is closed. 1 through w are live. w+1 is unseen.
abbrev State := Nat → Nat
def init (w : Nat) : State := fun _ => w+1
def fade (rank : Bool) (w t v : Nat) :=
  if v=w+1 then v else if rank=true ∧ t≤w ∧ v≤t then v else v-1
def step (rank : Bool) (w : Nat) (a : State) (x : Nat) : State :=
  fun i => if i=x then w else fade rank w (a x) (a i)

-- Two possible starting states agree on the entire observation tree of
-- depth d. Both sides halt on a zero, so no later answer is requested.
def agree (n w : Nat) (rank : Bool) : Nat → State → State → Prop
  | 0,_,_ => True
  | d+1,a,b => ∀ x, x<n → (0<a x ↔ 0<b x) ∧
       (0<a x → agree n w rank d (step rank w a x) (step rank w b x))

def fit (n w : Nat) (a : State) := ∀ i, i<n → a i≤w+1
def capped (n d : Nat) (a b : State) := ∀ i, i<n → min d (a i)=min d (b i)

variable {a b : State} {n w d x i : Nat} {rank : Bool}
theorem reverse (same : agree n w rank d a b) : agree n w rank d b a := by
  induction d generalizing a b with
  | zero => trivial
  | succ d ih =>
    intro x hx
    obtain ⟨p,h⟩ := same x hx
    exact ⟨p.symm,fun go => ih (h (p.mpr go))⟩

theorem step_fit (h : fit n w a) (x : Nat) : fit n w (step rank w a x) := by
  intro i hi
  have := h i hi
  unfold step fade
  split <;> first | omega | split <;> first | omega | split <;> omega

theorem tick (u : a i≤w+1) (v : b i≤w+1)
    (eq : min (d+1) (a i)=min (d+1) (b i)) :
    min d (step false w a x i) = min d (step false w b x i) := by
  simp only [step,fade,Bool.false_eq_true,false_and,↓reduceIte]
  split <;> first | rfl | split <;> split <;> omega

theorem turns_suffice (fa : fit n w a) (fb : fit n w b) (e : capped n d a b) :
    agree n w false d a b := by
  induction d generalizing a b with
  | zero => trivial
  | succ d ih =>
    intro x hx
    have here := e x hx
    refine ⟨by omega,?_⟩
    intro _
    exact ih (step_fit fa x) (step_fit fb x) fun i hi => tick (fa _ hi) (fb _ hi) (e i hi)

theorem turns_probe (pos : 0<w) (hx : x<n) (hi : i<n) (ne : i≠x)
    (u : a i ≤ w+1) (v : b i ≤ w+1)
    (go : 0<a x) (same : agree n w false d a b) : min d (a i)=min d (b i) := by
  induction d generalizing a b with
  | zero => simp
  | succ d ih =>
    have now := (same i hi).1
    have cont := (same x hx).2 go
    have h := ih (a:=step false w a x) (b:=step false w b x)
      (by simp [step,ne,fade];split <;> omega)
      (by simp [step,ne,fade];split <;> omega)
      (by simp [step,pos]) cont
    simp [step,ne,fade] at h
    split at h <;> split at h <;> omega

-- An actual nonempty history always has a newest ID. This handles the
-- case of a single nonclosed ID, when there is no other useful filler.
def latest (n w : Nat) (a : State) := a=init w ∨ ∃ i, i<n ∧ a i=w
theorem turns (pos : 0<w) (many : 2≤n) (fa : fit n w a) (fb : fit n w b)
    (la : latest n w a) (lb : latest n w b) :
    agree n w false d a b ↔ capped n d a b := by
  refine ⟨?_,turns_suffice fa fb⟩
  intro h i hi
  cases d with
  | zero => simp
  | succ d =>
    by_cases probe : ∃ x, x<n ∧ i≠x ∧ 0<a x
    · obtain ⟨x,hx,ne,go⟩ := probe
      exact turns_probe pos hx hi ne (fa _ hi) (fb _ hi) go h
    · have find : ∀ f, latest n w f → (∀ x, x<n → (0<a x ↔ 0<f x)) → f i=w := by
        intro f recent same
        rcases recent with e|⟨y,hy,live⟩
        · have witness : ∃ x, x<n ∧ i≠x := by
            by_cases j : i=0
            · exact ⟨1,many,by omega⟩
            · exact ⟨0,by omega,j⟩
          obtain ⟨x,hx,ne⟩ := witness
          exact False.elim (probe ⟨x,hx,ne,(same x hx).mpr (by simp [e,init])⟩)
        · by_cases eq : i=y
          · rw [eq];exact live
          · exact False.elim (probe ⟨y,hy,eq,(same y hy).mpr (by omega)⟩)
      rw [find a la (fun _ _ => Iff.rfl),find b lb (fun j hj => (h j hj).1)]

def run (rank : Bool) (w : Nat) : List Nat → State
  | [] => init w
  | i::h => step rank w (run rank w h) i

theorem actual (pos : 0<w) (many : 2≤n) {h g : List Nat}
    (vh : Warning.valid n h) (vg : Warning.valid n g) :
    agree n w false d (run false w h) (run false w g) ↔
    capped n d (run false w h) (run false w g) := by
  have range : ∀ t, fit n w (run false w t) := by
    intro t
    induction t with
    | nil => exact fun _ _ => Nat.le_refl _
    | cons i _ ih => exact step_fit ih i
  have last : ∀ t, Warning.valid n t → latest n w (run false w t) := by
    intro t ht
    cases t with
    | nil => exact Or.inl rfl
    | cons i t => exact Or.inr ⟨i,ht i (by simp),by simp [run,step]⟩
  exact turns pos many (range h) (range g) (last h vh) (last g vg)
end Clock
