import Runs
namespace Gaps
open Bell

abbrev Domain := Card → Prop
abbrev Link := Card → Card → Prop
def live (n : Nat) (p : Mask) (u : Card) := Legal n u ∧ p (u.k-1)=true
def knows (P : Domain) (log : Card → Nat) :=
  ∀ u v, P u → P v → log u=log v → repair u=repair v
def adaptive (n : Nat) (P : Domain) (q : Nat) :=
  ∃ t, height t ≤ q ∧ knows P (record n t)
def fixed (n : Nat) (P : Domain) (q : Nat) :=
  ∃ xs : List Nat, xs.length ≤ q ∧ ∀ u v, P u → P v →
    (∀ i ∈ xs, i<n → (qty u i=1 ↔ qty v i=1)) → repair u=repair v

/-- A query on the first side can always be asked on the second side.
The answer may need a fixed reversal, chosen before seeing it. -/
def Tests (n m : Nat) (R : Link) :=
  ∀ i < n, ∃ j < m,
    (∀ u v, R u v → (qty u i=1 ↔ qty v j=1)) ∨
    (∀ u v, R u v → (qty u i=1 ↔ qty v j≠1))

def Carries (n m : Nat) (P Q : Domain) (R : Link) :=
  Tests n m R ∧ (∀ v, Q v → ∃ u, P u ∧ R u v) ∧
    ∀ u v x y, R u x → R v y → repair u=repair v → repair x=repair y

variable {n m q : Nat} {P Q : Domain} {R : Link}

theorem tree (h : Tests n m R) (t : Tree) :
    ∃ w, height w ≤ height t ∧ ∀ u v x y, R u x → R v y →
      logAt m x w=logAt m y w → logAt n u t=logAt n v t := by
  induction t with
  | leaf => exact ⟨.leaf,Nat.le_refl _,by intros;rfl⟩
  | ask i l r a b =>
    obtain ⟨L,d,f⟩ := a
    obtain ⟨T,e,g⟩ := b
    by_cases small : i<n
    · obtain ⟨j,jm,s|s⟩ := h i small
      · refine ⟨.ask j L T,by simp only [height];omega,?_⟩
        intro u v x y ux vy same
        simp only [logAt,jm,small,true_and,s u x ux,s v y vy] at same ⊢
        split at same <;> split at same
        · rw [ite_eq_left (by assumption),ite_eq_left (by assumption),g u v x y ux vy (by omega)]
        · omega
        · omega
        · rw [ite_eq_right (by assumption),ite_eq_right (by assumption),f u v x y ux vy (by omega)]
      · refine ⟨.ask j T L,by simp only [height];omega,?_⟩
        intro u v x y ux vy same
        simp only [logAt,jm,small,true_and,s u x ux,s v y vy] at same ⊢
        split at same <;> split at same
        · rw [ite_eq_right (by simp [*]),ite_eq_right (by simp [*]),f u v x y ux vy (by omega)]
        · omega
        · omega
        · rw [ite_eq_left (by assumption),ite_eq_left (by assumption),g u v x y ux vy (by omega)]
    · refine ⟨L,by simp only [height];omega,?_⟩
      intro u v x y ux vy same
      simp only [logAt,small,false_and,ite_false,f u v x y ux vy same]

theorem move (h : Carries n m P Q R) (s : adaptive n P q) : adaptive m Q q := by
  obtain ⟨t,d,f⟩ := s
  obtain ⟨w,e,g⟩ := tree h.1 t
  refine ⟨w,by omega,?_⟩
  intro x y a b same
  obtain ⟨u,hu,r⟩ := h.2.1 x a
  obtain ⟨v,hv,l⟩ := h.2.1 y b
  exact h.2.2 _ _ _ _ r l (f u v hu hv (g _ _ _ _ r l same))

theorem panel (h : Tests n m R) (xs : List Nat) :
    ∃ ys : List Nat, ys.length ≤ xs.length ∧ ∀ u v x y, R u x → R v y →
      (∀ j ∈ ys, j<m → (qty x j=1 ↔ qty y j=1)) →
      ∀ i ∈ xs, i<n → (qty u i=1 ↔ qty v i=1) := by
  induction xs with
  | nil => exact ⟨[],Nat.le_refl _,by simp⟩
  | cons i xs ih =>
    obtain ⟨ys,e,g⟩ := ih
    by_cases l : i<n
    · obtain ⟨j,r,t⟩ := h i l
      refine ⟨j::ys,by simpa using e,?_⟩
      intro u v x y p q all k mem kn
      rcases List.mem_cons.mp mem with eq|eq
      · subst k
        have w := all j (by simp) r
        rcases t with a|a
        · rw [a _ _ p,a _ _ q,w]
        · rw [a _ _ p,a _ _ q,ne_eq,ne_eq,w]
      · exact g _ _ _ _ p q (fun i ii => all i (by simp [ii])) k eq kn
    · refine ⟨ys,by simp only [List.length_cons];omega,?_⟩
      intro u v x y p q all k mem kn
      exact g _ _ _ _ p q all k ((List.mem_cons.mp mem).resolve_left (by omega)) kn

theorem list_move (h : Carries n m P Q R) (s : fixed n P q) : fixed m Q q := by
  obtain ⟨xs,d,f⟩ := s
  obtain ⟨ys,e,g⟩ := panel h.1 xs
  refine ⟨ys,by omega,?_⟩
  intro x y a b same
  obtain ⟨u,hu,r⟩ := h.2.1 x a
  obtain ⟨v,hv,l⟩ := h.2.1 y b
  exact h.2.2 _ _ _ _ r l (f u v hu hv (g _ _ _ _ r l same))

theorem full_fixed (odd : n%2=1) (q : Nat) : fixed n (Legal n) q ↔ n ≤ q := by
  have tools (xs : List Nat) :
      (∀ u v, Legal n u → Legal n v → (∀ i ∈ xs, i<n → (qty u i=1 ↔ qty v i=1)) →
        repair u=repair v) ↔ Knows n (Bell.panel n (· ∈ xs)) := by
    constructor
    · intro f u v a b same
      apply f u v a b
      intro i l t
      have := congrFun same i
      simpa [Bell.panel,t,l] using this
    · intro g u v a b h
      apply g u v a b
      funext i
      apply propext
      exact ⟨fun ⟨t,l,e⟩ => ⟨t,l,(h i l t).mp e⟩,fun ⟨t,l,e⟩ => ⟨t,l,(h i l t).mpr e⟩⟩
  constructor
  · rintro ⟨xs,d,w⟩
    have sub : List.range n ⊆ xs := fun i hi =>
      (fixed_iff odd _).mp ((tools xs).mp w) i (List.mem_range.mp hi)
    have z := List.nodup_range.length_le_of_subset sub
    simp only [List.length_range] at z
    omega
  · intro b
    exact ⟨List.range n,by simpa using b,(tools _).mpr
      ((fixed_iff odd _).mpr fun _ hi => List.mem_range.mpr hi)⟩
end Gaps
