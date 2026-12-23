import Route
namespace Window.Samples
open Window.K Window.Warning

def finish (k r : ℕ) : List ℕ :=
  let A := (along r k).2
  if A = 2^A.log2 then [r] else []

/-- Search the rows r+stride m a*t below a strict upper bound.
    Recursion is on fuel. Each step advances the input precision by
    at least one digit, including when no digit was forced. -/
def scan (k m upper : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0,r,_ => if upper ≤ r then [] else finish k r
  | fuel+1,r,a =>
    if upper ≤ r then [] else
    let q := stride m a
    if upper ≤ r+q then finish k r else
    match route k m a r (bits k a r) with
    | none => []
    | some (_,0) =>
      scan k m upper fuel r (a+1) ++ scan k m upper fuel (r+q) (a+1)
    | some (u,e+1) => scan k m upper fuel (r+q*u) (a+(e+1))

def outcome (k m upper r a n : ℕ) : Prop :=
  (∃ t, n=r+stride m a*t) ∧ n < upper ∧ Extra n k

theorem finish_iff (k r n : ℕ) (lo : k < r) : n ∈ finish k r ↔ n=r ∧ Extra n k := by
  simp only [finish,along_exact]
  split
  · rename_i e
    rw [List.mem_singleton]
    exact ⟨fun h => ⟨h,by rw [h,power_iff];exact ⟨lo,_,e⟩⟩,And.left⟩
  · rename_i bad
    refine iff_of_false (List.not_mem_nil) ?_
    rintro ⟨rfl,hit⟩
    obtain ⟨_,b,h⟩ := (power_iff _ _).mp hit
    exact bad (by rw [h,Nat.log2_two_pow])

theorem one_left (k m upper r a n : ℕ) (lo : k<r) (live : r<upper)
    (last : upper ≤ r+stride m a) :
    n ∈ finish k r ↔ outcome k m upper r a n := by
  rw [finish_iff _ _ _ lo]
  constructor
  · rintro ⟨rfl,hit⟩
    exact ⟨⟨0,by simp⟩,live,hit⟩
  · rintro ⟨⟨t,rfl⟩,lt,h⟩
    cases t with
    | zero => exact ⟨by simp,h⟩
    | succ t =>
      rw [Nat.mul_succ] at lt
      omega

theorem past {k m upper r a n : ℕ} (closed : upper ≤ r) :
    ¬ outcome k m upper r a n := by
  rintro ⟨⟨t,rfl⟩,lt,_⟩
  omega

theorem cut_none {k m upper r a n : ℕ} (hi : k < 2*2^m)
    (path : route k m a r (bits k a r) = none) :
    ¬ outcome k m upper r a n := by
  rintro ⟨⟨t,rfl⟩,_,h⟩
  exact (route_empty _ _ _ _ _ hi (min_le_right _ _)).mp path _ (necessary a h)

theorem pair_branches (k m upper r a n : ℕ) :
    outcome k m upper r a n ↔ outcome k m upper r (a+1) n ∨
      outcome k m upper (r+stride m a) (a+1) n := by
  have eq : stride m (a+1)=stride m a *2 := Nat.pow_succ _ _
  simp only [outcome,eq,mul_assoc]
  constructor
  · rintro ⟨⟨t,rfl⟩,lt,h⟩
    rcases Nat.even_or_odd' t with ⟨u,e|e⟩
    · exact Or.inl ⟨⟨u,by rw [e]⟩,lt,h⟩
    · exact Or.inr ⟨⟨u,by rw [e];ring⟩,lt,h⟩
  · rintro (⟨⟨u,eq⟩,lt,h⟩|⟨⟨u,eq⟩,lt,h⟩)
    · exact ⟨⟨2*u,eq⟩,lt,h⟩
    · exact ⟨⟨2*u+1,by rw [eq];ring⟩,lt,h⟩

theorem jump_branch {k m upper r a n e u : ℕ}
    (hi : k < 2*2^m) (path : route k m a r (bits k a r) = some (u,e)) :
    outcome k m upper r a n ↔ outcome k m upper (r+stride m a*u) (a+e) n := by
  have eq : stride m (a+e)=stride m a * 2^e := by rw [stride,stride,←pow_add,Nat.add_assoc]
  rw [outcome,outcome,eq]
  constructor
  · rintro ⟨⟨t,rfl⟩,lt,h⟩
    have same := (route_unique _ _ _ _ _ _ _ hi (min_le_right _ _) path t).mp (necessary a h)
    refine ⟨⟨t/2^e,?_⟩,lt,h⟩
    rw [Nat.add_assoc,Nat.mul_assoc,←Nat.mul_add,←same,Nat.mod_add_div]
  · rintro ⟨⟨t,rfl⟩,lt,h⟩
    exact ⟨⟨u+2^e*t,by ring⟩,lt,h⟩

theorem scan_iff (k m upper fuel r a n : ℕ)
    (hi : k < 2*2^m) (lo : k < r) (depth : upper ≤ r+stride m (a+fuel)) :
    n ∈ scan k m upper fuel r a ↔ outcome k m upper r a n := by
  induction fuel generalizing r a with
  | zero =>
    rw [scan]
    split
    · exact iff_of_false (List.not_mem_nil) (past (by assumption))
    · exact one_left _ _ _ _ _ _ (by omega) (by omega) depth
  | succ f ih =>
    rw [scan]
    dsimp only
    split
    · exact iff_of_false (List.not_mem_nil) (past (by assumption))
    split
    · exact one_left _ _ _ _ _ _ (by omega) (by omega) (by assumption)
    have recurs (x e : ℕ) (lt : 0 < e) :
        n ∈ scan k m upper f (r+x) (a+e) ↔ outcome k m upper (r+x) (a+e) n := by
      have enough : stride m (a+(f+1)) ≤ stride m (a+e+f) :=
        Nat.pow_le_pow_right (by decide : 0<2) (by omega : m+(a+(f+1))≤m+(a+e+f))
      exact ih _ _ (by omega) (by omega)
    split
    · exact iff_of_false (List.not_mem_nil) (cut_none hi (by assumption))
    · rw [List.mem_append]
      exact (or_congr (recurs 0 1 (by decide)) (recurs _ 1 (by decide))).trans
        (pair_branches _ _ _ _ a _).symm
    · rename_i u e path
      exact (recurs _ _ (Nat.succ_pos e)).trans (jump_branch hi path).symm

end Window.Samples
