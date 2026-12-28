import DeskRoutes
namespace Sections
open DeskRoutes

abbrev Setting := Nat → Bool
abbrev Query := Setting → Nat
abbrev Rule := Query → Nat → Prop
abbrev Family := Setting → Prop
abbrev Plan := List (Query × Nat)
def whole : Family := fun _ => True
def refineBy (s : Family) (q : Query) (v : Nat) : Family := fun w => s w ∧ q w=v
def settles (n : Nat) (s : Family) :=
  ∀ a b, s a → s b → track a n=track b n
def bill : Plan → Nat
  | [] => 0
  | (_,c)::p => c+bill p
def licensed (r : Rule) (p : Plan) := ∀ x∈p, r x.1 x.2
def equalOn (p : Plan) (w v : Setting) := ∀ x∈p, x.1 w=x.1 v
def distinguishes (n : Nat) (p : Plan) :=
  ∀ a b, equalOn p a b → track a n=track b n
def fixed (n : Nat) (r : Rule) (b : Nat) :=
  ∃ p, licensed r p ∧ bill p≤b ∧ distinguishes n p

-- Each branch has its own current family. An impossible answer has an
-- empty branch, which costs no additional questions.
inductive Play (n : Nat) (r : Rule) : Nat → Family → Prop
  | done {b s} (finish : settles n s) : Play n r b s
  | ask {b s} (q : Query) (c u : Nat) (ok : r q c) (money : c+u≤b)
      (later : ∀ v, Play n r u (refineBy s q v)) : Play n r b s
def adaptive (n : Nat) (r : Rule) (b : Nat) := Play n r b whole

theorem inserted (w : Setting) (n : Nat) :
    clean Port (add Port (rail n w) (top n) entry) ↔ track w n=true := by
  have e : clean Port (add Port (rail n w) (top n) entry) ↔ ¬ReturnRail n w :=
    insert_law _ _ _ _ (rail_law n w).1
  rw [e,show ReturnRail n w ↔ track w n=false from (rail_law n w).2]
  cases track w n <;> simp

variable {p : Plan} {r : Rule} {s : Family} {n b : Nat} {q : Query} {c : Nat}
theorem consRule (ok : licensed r ((q,c)::p)) : r q c ∧ licensed r p :=
  ⟨ok (q,c) (by simp),fun x hx => ok x (List.mem_cons_of_mem _ hx)⟩
theorem consAgree (w v : Setting) :
    equalOn ((q,c)::p) w v ↔ q w=q v ∧ equalOn p w v := by
  constructor
  · intro e;exact ⟨e (q,c) (by simp),fun x hx => e x (List.mem_cons_of_mem _ hx)⟩
  · rintro ⟨e,h⟩ x hx
    rcases List.mem_cons.mp hx with eq|m
    · subst x;exact e
    · exact h x m

theorem useList (ok : licensed r p) (room : bill p≤b)
    (works : ∀ w v, s w → s v → equalOn p w v → track w n=track v n) :
    Play n r b s := by
  induction p generalizing s b with
  | nil =>
    exact .done (fun w v x y => works _ _ x y (by intro z h;contradiction))
  | cons a p ih =>
    obtain ⟨q,c⟩ := a
    obtain ⟨first,rest⟩ := consRule ok
    refine .ask q c (bill p) first room ?_
    intro z;apply ih rest (Nat.le_refl _)
    intro w v x y e
    exact works _ _ x.1 y.1 ((consAgree _ _).mpr ⟨x.2.trans y.2.symm,e⟩)

theorem later (h : fixed n r b) : adaptive n r b := by
  obtain ⟨p,ok,money,done⟩ := h
  exact useList ok money (fun w v _ _ => done w v)

-- The actual branch on one setting must defeat every rival to it.
theorem atSetting (win : Play n r b s) (w : Setting) (live : s w) :
    ∃ p, licensed r p ∧ bill p≤b ∧ ∀ v, s v → equalOn p w v → track w n=track v n := by
  induction win with
  | done finish =>
    exact ⟨[],by intro _ h;contradiction,Nat.zero_le _,fun v hv _ => finish _ _ live hv⟩
  | ask q c u ok money _ ih =>
    obtain ⟨p,valid,left,beats⟩ := ih (q w) ⟨live,rfl⟩
    refine ⟨(q,c)::p,?_,by rw [bill];omega,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with e|m
      · subst x;exact ok
      · exact valid _ m
    · intro v hv h
      obtain ⟨head,rest⟩ := (consAgree _ _).mp h
      exact beats _ ⟨hv,head.symm⟩ rest
end Sections
