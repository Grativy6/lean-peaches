import SmallMessages

namespace LocalTalk
open Candidates Inspect SmallMessages
set_option maxHeartbeats 40000000
set_option maxRecDepth 12288


-- One branch can choose any next seat and any bit of that seat's own row.
inductive Seat | A | B | C | D
open Seat
def atSeat (j : Seat) (xs : List Nat) :=
  xs[match j with | A => 0 | B => 1 | C => 2 | D => 3]?.getD 0

inductive Plan where
  | guess (t : Code)
  | ask (j : Seat) (test : Nat → Bool) (yes no : Plan)
open Plan
def run (xs : List Nat) : Plan → Code
  | guess t => t
  | ask j f y n => if f (atSeat j xs) then run xs y else run xs n
def depth : Plan → Nat
  | guess _ => 0
  | ask _ _ y n => 1 + max (depth y) (depth n)
def leaves : Plan → List Code
  | guess t => [t]
  | ask _ _ y n => leaves y ++ leaves n

def LocalExact (u : Nat) (p : Plan) :=
  ∀ t, t ∈ choices u none → ∀ xs, xs.Perm (rows t) → run xs p = t

theorem leaf_law (xs : List Nat) (p : Plan) : run xs p ∈ leaves p := by
  induction p with
  | guess t => simp [run,leaves]
  | ask j f y n hy hn =>
    simp only [run,leaves,List.mem_append]
    split
    · exact Or.inl hy
    · exact Or.inr hn

theorem size_law (p : Plan) : (leaves p).length ≤ 2^depth p := by
  induction p with
  | guess t => simp [leaves,depth]
  | ask j f y n hy hn =>
    simp only [depth,leaves,List.length_append]
    rw [Nat.add_comm 1,Nat.pow_succ]
    have a := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_max_left (depth y) (depth n))
    have b := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_max_right (depth y) (depth n))
    omega

theorem lengths_law (t : Code) (i : t∈quartets) : (rows t).length=4 := by
  have h := List.all_eq_true.mp pass4_law t i
  simp only [inspect,Bool.and_eq_true,beq_iff_eq] at h
  exact h.1.1.1.1.1

theorem place_law (ls : List Nat) (h : ls.length=4) (x : Nat) (i : x∈ls) (j : Seat) :
    ∃ xs, xs.Perm ls ∧ atSeat j xs=x := by
  have p := (List.perm_cons_erase i).symm
  generalize ls.erase x = ys at p
  have e := p.length_eq.trans h
  rcases ys with _|⟨a,_|⟨b,_|⟨c,ds⟩⟩⟩
  · simp at e
  · simp at e
  · simp at e
  have q := (List.Perm.swap x a (b::c::ds)).trans p
  have r := (List.Perm.cons a (List.Perm.swap x b (c::ds))).trans q
  cases j with
  | A => exact ⟨_,p,rfl⟩
  | B => exact ⟨_,q,rfl⟩
  | C => exact ⟨_,r,rfl⟩
  | D => exact ⟨_,(List.Perm.cons a (List.Perm.cons b (List.Perm.swap x c ds))).trans r,rfl⟩

def overlap (t : Code) := (choices t.1 none).all (fun s =>
  (rows t).any (fun x => (rows s).contains x))

theorem overlaps_law : quartets.all overlap = true := by decide +kernel

theorem pair_law (u : Nat) (t s : Code) (i : t∈choices u none) (k : s∈choices u none) :
    ∃ x, x∈rows t ∧ x∈rows s := by
  obtain ⟨m,e,_⟩ := (choices_law _ _ _).mp i
  have h := List.all_eq_true.mp overlaps_law t m
  unfold overlap at h
  rw [e] at h
  simpa using List.all_eq_true.mp h s k

-- There is always a possible first reply still compatible with every team.
theorem reply_law (u : Nat) (j : Seat) (f : Nat → Bool) :
    ∃ b : Bool, ∀ t, t∈choices u none →
      ∃ xs, xs.Perm (rows t) ∧ f (atSeat j xs)=b := by
  classical
  by_cases h : ∀ t, t∈choices u none → ∃ x, x∈rows t ∧ f x=true
  · refine ⟨true,?_⟩
    intro t i
    obtain ⟨x,m,e⟩ := h t i
    obtain ⟨xs,p,q⟩ := place_law _ (lengths_law _ ((choices_law _ _ _).mp i).1) _ m j
    exact ⟨xs,p,by rw [q,e]⟩
  refine ⟨false,?_⟩
  intro t i
  have step : ∃ x, x∈rows t ∧ f x=false := by
    apply Classical.byContradiction
    intro bad
    apply h
    intro s k
    obtain ⟨x,m,a⟩ := LocalTalk.pair_law u t s i k
    refine ⟨x,a,?_⟩
    cases b : f x with
    | true => rfl
    | false => exact False.elim (bad ⟨x,m,b⟩)
  obtain ⟨x,m,e⟩ := step
  obtain ⟨xs,p,q⟩ := place_law _ (lengths_law _ ((choices_law _ _ _).mp i).1) _ m j
  exact ⟨xs,p,by rw [q,e]⟩

theorem lower_law (u : Nat) (h : multiplicity u=5) (p : Plan) (ok : LocalExact u p) :
    4≤depth p := by
  have bound (a : Plan) (sub : ∀ t, t∈choices u none → t∈leaves a) : 3≤depth a := by
    apply (width_law _).mp
    rw [←h,←bare_law]
    exact Nat.le_trans ((SmallMessages.distinct_law u none).length_le_of_subset
      (fun {_} i => sub _ i)) (size_law a)
  cases p with
  | guess t =>
    have big := bound (guess t) (fun s k => ok s k _ (List.Perm.refl _) ▸ leaf_law (rows s) (guess t))
    simp [depth] at big
  | ask j f y n =>
    obtain ⟨b,H⟩ := reply_law u j f
    have big := bound (if b then y else n) (by
      intro t i
      obtain ⟨xs,p,e⟩ := H t i
      have eq := ok t i xs p
      simp only [run,e] at eq
      have L := leaf_law xs (if b then y else n)
      cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at eq L ⊢ <;> rw [←eq] <;> exact L)
    simp only [depth]
    cases b <;> simp at big <;> omega
end LocalTalk
