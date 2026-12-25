import Init

/-!
Three scopes and one draw. A row is a total Boolean assignment to the fields.
A report is a collection of possible rows. Only a row's restriction to its
reviewer's scope is observed. There is no additional global rule on draws.

The positive direction and the explicit counterexample need no enumeration
or equality test on fields. The finite results only need a list covering
shared fields, even when the field type is infinite.
-/
namespace Shape

variable {X : Type}

abbrev Scope (X : Type) := X → Bool
abbrev Row (X : Type) := X → Bool
abbrev Report (X : Type) := Row X → Prop

def Fits (P : Scope X) (a w : Row X) : Prop :=
  ∀ i, P i = true → a i = w i

def Agree (P Q : Scope X) (a b : Row X) : Prop :=
  ∀ i, P i = true → Q i = true → a i = b i

def Matches (P Q : Scope X) (A B : Report X) : Prop :=
  (∀ a, A a → ∃ b, B b ∧ Agree P Q a b) ∧
  (∀ b, B b → ∃ a, A a ∧ Agree Q P b a)

def Local (P Q R : Scope X) (A B C : Report X) : Prop :=
  Matches P Q A B ∧ Matches Q R B C ∧ Matches R P C A

def Valid (P Q R : Scope X) (A B C : Report X) : Prop :=
  (∃ a, A a) ∧ (∃ b, B b) ∧ (∃ c, C c) ∧ Local P Q R A B C

def Realizes (P : Scope X) (A : Report X) (w : Row X) : Prop :=
  ∃ a, A a ∧ Fits P a w

def Joint (P Q R : Scope X) (A B C : Report X) : Prop :=
  ∃ w, Realizes P A w ∧ Realizes Q B w ∧ Realizes R C w

def ExtendsOne (P Q R : Scope X) (A B C : Report X) : Prop :=
  ∀ a, A a → ∃ w, Fits P a w ∧ Realizes Q B w ∧ Realizes R C w

def Extends (P Q R : Scope X) (A B C : Report X) : Prop :=
  ExtendsOne P Q R A B C ∧ ExtendsOne Q R P B C A ∧ ExtendsOne R P Q C A B

def Covered (P Q R : Scope X) : Prop :=
  ∀ i, P i = true → Q i = true → R i = true

def Tree (P Q R : Scope X) : Prop :=
  Covered P Q R ∨ Covered Q R P ∨ Covered R P Q

def Guarantee (P Q R : Scope X) : Prop :=
  ∀ A B C, Valid P Q R A B C → Joint P Q R A B C

def FullGuarantee (P Q R : Scope X) : Prop :=
  ∀ A B C, Local P Q R A B C → Extends P Q R A B C

variable {P Q R : Scope X} {A B C : Report X} {a b c : Row X}

theorem agree_flip (h : Agree P Q a b) : Agree Q P b a :=
  fun i hq hp => (h i hp hq).symm

theorem local_rotate (h : Local P Q R A B C) : Local Q R P B C A := by
  obtain ⟨hab,hbc,hca⟩ := h
  exact ⟨hbc,hca,hab⟩

theorem tree_rotate (h : Tree P Q R) : Tree Q R P := by
  rcases h with h|h|h
  · exact Or.inr (Or.inr h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-- Three concrete rows with pairwise agreement can always be pasted. -/
theorem paste (ab : Agree P Q a b) (bc : Agree Q R b c) (ca : Agree R P c a) :
    ∃ w, Fits P a w ∧ Fits Q b w ∧ Fits R c w := by
  refine ⟨fun i => if P i then a i else if Q i then b i else c i, ?_, ?_, ?_⟩
  · intro i hp
    exact (ite_eq_left hp).symm
  · intro i hq
    dsimp only
    split
    · next hp => exact (ab i hp hq).symm
    · rfl
  · intro i hr
    dsimp only
    split
    · next hp => exact ca i hr hp
    · split
      · next hq => exact (bc i hq hr).symm
      · rfl

/-- If R covers the P,Q overlap, matching to R fixes this overlap too. -/
theorem through_center (cover : Covered P Q R) (bc : Agree Q R b c)
    (ca : Agree R P c a) : Agree P Q a b := by
  intro i hp hq
  have hr := cover i hp hq
  exact (ca i hr hp).symm.trans (bc i hq hr).symm

theorem extend_one (t : Tree P Q R) (v : Local P Q R A B C) :
    ExtendsOne P Q R A B C := by
  obtain ⟨ab,bc,ca⟩ := v
  intro a ha
  have chooseRows : ∃ b c, B b ∧ C c ∧ Agree P Q a b ∧ Agree Q R b c ∧ Agree R P c a := by
    rcases t with h|h|h
    · obtain ⟨c,hc,ac⟩ := ca.2 a ha
      obtain ⟨b,hb,cb⟩ := bc.2 c hc
      exact ⟨b,c,hb,hc,through_center h (agree_flip cb) (agree_flip ac),
        agree_flip cb,agree_flip ac⟩
    · obtain ⟨b,hb,ab'⟩ := ab.1 a ha
      obtain ⟨c,hc,ac⟩ := ca.2 a ha
      exact ⟨b,c,hb,hc,ab',through_center h (agree_flip ac) ab',agree_flip ac⟩
    · obtain ⟨b,hb,ab'⟩ := ab.1 a ha
      obtain ⟨c,hc,bc'⟩ := bc.1 b hb
      exact ⟨b,c,hb,hc,ab',bc',through_center h ab' bc'⟩
  obtain ⟨b,c,hb,hc,ab',bc',ca'⟩ := chooseRows
  obtain ⟨w,hp,hq,hr⟩ := paste ab' bc' ca'
  exact ⟨w,hp,⟨b,hb,hq⟩,⟨c,hc,hr⟩⟩

theorem full_of_tree (t : Tree P Q R) : FullGuarantee P Q R := by
  intro A B C h
  exact ⟨extend_one t h, extend_one (tree_rotate t) (local_rotate h),
    extend_one (tree_rotate (tree_rotate t)) (local_rotate (local_rotate h))⟩

theorem guarantee_of_full (g : FullGuarantee P Q R) : Guarantee P Q R := by
  intro A B C h
  obtain ⟨a,ha⟩ := h.1
  obtain ⟨w,hp,hq,hr⟩ := (g A B C h.2.2.2).1 a ha
  exact ⟨w,⟨a,ha,hp⟩,hq,hr⟩

theorem guarantee_of_tree (t : Tree P Q R) : Guarantee P Q R :=
  guarantee_of_full (full_of_tree t)

/- The bad configuration has a field on each overlap hidden from the third
   reviewer. To extend a given row to a partner, keep its entire visible part
   and fill all hidden fields with the required bit. This preserves arbitrarily
   large overlaps, including fields shared by all three reviewers. -/

def Private (P Q R : Scope X) (i : X) : Prop :=
  P i = true ∧ Q i = true ∧ R i = false

def EqualAt (i j : X) : Report X := fun w => w i = w j
def OppositeAt (i j : X) : Report X := fun w => w i ≠ w j

def fill (P : Scope X) (a : Row X) (v : Bool) : Row X :=
  fun i => if P i then a i else v

theorem kept {i : X} (h : P i = true) (a : Row X) (v : Bool) :
    fill P a v i = a i := ite_eq_left h

theorem set_hidden {i : X} (h : P i = false) (a : Row X) (v : Bool) :
    fill P a v i = v := ite_eq_right (by rw [h]; decide)

theorem fill_agree (P Q : Scope X) (a : Row X) (v : Bool) :
    Agree P Q a (fill P a v) := fun _ hp _ => (kept hp _ _).symm

theorem bit_differs (v : Bool) : v ≠ !v := by cases v <;> decide

variable {x y z : X}

/-- P equates x and z, Q equates x and y, R separates y and z.
    Each report is nonempty and every row has both kinds of partners. -/
theorem triangle_valid (hx : Private P Q R x) (hy : Private Q R P y)
    (hz : Private R P Q z) :
    Valid P Q R (EqualAt x z) (EqualAt x y) (OppositeAt y z) := by
  obtain ⟨px,qx,rx⟩ := hx
  obtain ⟨qy,ry,py⟩ := hy
  obtain ⟨rz,pz,qz⟩ := hz
  refine ⟨⟨fun _ => false,rfl⟩,⟨fun _ => false,rfl⟩,⟨P,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact fun h => Bool.noConfusion (py.symm.trans (h.trans pz))
  · intro a _
    exact ⟨fill P a (a x), (kept px a _).trans (set_hidden py a _).symm, fill_agree _ _ _ _⟩
  · intro b _
    exact ⟨fill Q b (b x), (kept qx b _).trans (set_hidden qz b _).symm, fill_agree _ _ _ _⟩
  · intro b _
    refine ⟨fill Q b (!b y), ?_, fill_agree _ _ _ _⟩
    intro h
    exact bit_differs (b y) ((kept qy b _).symm.trans (h.trans (set_hidden qz b _)))
  · intro c _
    exact ⟨fill R c (c y), (set_hidden rx c _).trans (kept ry c _).symm, fill_agree _ _ _ _⟩
  · intro c _
    exact ⟨fill R c (c z), (set_hidden rx c _).trans (kept rz c _).symm, fill_agree _ _ _ _⟩
  · intro a _
    refine ⟨fill P a (!a z), ?_, fill_agree _ _ _ _⟩
    intro h
    exact bit_differs (a z) ((kept pz a _).symm.trans (h.symm.trans (set_hidden py a _)))

theorem triangle_impossible (hx : Private P Q R x) (hy : Private Q R P y)
    (hz : Private R P Q z) :
    ¬Joint P Q R (EqualAt x z) (EqualAt x y) (OppositeAt y z) := by
  rintro ⟨w,⟨a,ha,pa⟩,⟨b,hb,qb⟩,⟨c,hc,rc⟩⟩
  have wxz := (pa x hx.1).symm.trans (ha.trans (pa z hz.2.1))
  have wxy := (qb x hx.2.1).symm.trans (hb.trans (qb y hy.1))
  exact hc ((rc y hy.2.1).trans ((wxy.symm.trans wxz).trans (rc z hz.1).symm))

theorem triangle_obstruction (hx : Private P Q R x) (hy : Private Q R P y)
    (hz : Private R P Q z) : ¬Guarantee P Q R :=
  fun g => triangle_impossible hx hy hz (g _ _ _ (triangle_valid hx hy hz))

/-- A containment test either succeeds everywhere or supplies a bad field. -/
def Test (P Q R : Scope X) : Prop :=
  Covered P Q R ∨ ∃ i, Private P Q R i

def Triangle (P Q R : Scope X) : Prop :=
  ∃ x y z, Private P Q R x ∧ Private Q R P y ∧ Private R P Q z

def Failure (P Q R : Scope X) : Prop :=
  ∃ A B C, Valid P Q R A B C ∧ ¬Joint P Q R A B C

theorem classify (pq : Test P Q R) (qr : Test Q R P) (rp : Test R P Q) :
    Tree P Q R ∨ Triangle P Q R := by
  rcases pq with h|⟨x,hx⟩
  · exact Or.inl (Or.inl h)
  rcases qr with h|⟨y,hy⟩
  · exact Or.inl (Or.inr (Or.inl h))
  rcases rp with h|⟨z,hz⟩
  · exact Or.inl (Or.inr (Or.inr h))
  exact Or.inr ⟨x,y,z,hx,hy,hz⟩

theorem shape_of_split (split : Tree P Q R ∨ Triangle P Q R) :
    Guarantee P Q R ↔ Tree P Q R := by
  refine ⟨fun g => ?_, guarantee_of_tree⟩
  rcases split with t|⟨x,y,z,hx,hy,hz⟩
  · exact t
  · exact False.elim (triangle_obstruction hx hy hz g)

theorem failure_of_split (split : Tree P Q R ∨ Triangle P Q R) :
    Failure P Q R ↔ Triangle P Q R := by
  constructor
  · rintro ⟨A,B,C,h,none⟩
    rcases split with t|tri
    · exact False.elim (none (guarantee_of_tree t A B C h))
    · exact tri
  · rintro ⟨x,y,z,hx,hy,hz⟩
    exact ⟨EqualAt x z, EqualAt x y, OppositeAt y z,
      triangle_valid hx hy hz, triangle_impossible hx hy hz⟩

def Covers (fields : List X) (P Q : Scope X) : Prop :=
  ∀ i, P i = true → Q i = true → i ∈ fields

def Inventory (fields : List X) (P Q R : Scope X) : Prop :=
  Covers fields P Q ∧ Covers fields Q R ∧ Covers fields R P

/-- Order, duplicates and extra fields in the list do not matter. -/
theorem finite_test (P Q R : Scope X) (fields : List X) (cover : Covers fields P Q) :
    Test P Q R := by
  have scan (l : List X) : (∀ i, i ∈ l → P i = true → Q i = true → R i = true) ∨
      ∃ i, Private P Q R i := by
    induction l with
    | nil => exact Or.inl (fun i hi => False.elim (List.not_mem_nil hi))
    | cons i tail ih =>
      rcases ih with h|h
      · by_cases hp : P i = true
        · by_cases hq : Q i = true
          · cases hr : R i with
            | false => exact Or.inr ⟨i,hp,hq,hr⟩
            | true => exact Or.inl (List.forall_mem_cons.mpr ⟨fun _ _ => hr,h⟩)
          · exact Or.inl (List.forall_mem_cons.mpr ⟨fun _ q => False.elim (hq q),h⟩)
        · exact Or.inl (List.forall_mem_cons.mpr ⟨fun p _ => False.elim (hp p),h⟩)
      · exact Or.inr h
  rcases scan fields with h|h
  · exact Or.inl (fun i p q => h i (cover i p q) p q)
  · exact Or.inr h

theorem tree_or_triangle (fields : List X) (inv : Inventory fields P Q R) :
    Tree P Q R ∨ Triangle P Q R :=
  classify (finite_test P Q R fields inv.1) (finite_test Q R P fields inv.2.1)
    (finite_test R P Q fields inv.2.2)

theorem finite_shape_iff (fields : List X) (inv : Inventory fields P Q R) :
    Guarantee P Q R ↔ Tree P Q R :=
  shape_of_split (tree_or_triangle fields inv)

theorem finite_extend_iff (fields : List X) (inv : Inventory fields P Q R) :
    FullGuarantee P Q R ↔ Tree P Q R :=
  ⟨fun g => (finite_shape_iff fields inv).mp (guarantee_of_full g), full_of_tree⟩

/-- The bad shape admits an explicit failing triple of reports. -/
theorem finite_failure_iff (fields : List X) (inv : Inventory fields P Q R) :
    Failure P Q R ↔ Triangle P Q R :=
  failure_of_split (tree_or_triangle fields inv)

/-- For arbitrary fields use classical logic to decide the three tests. -/
theorem arbitrary_test (P Q R : Scope X) : Test P Q R := by
  rcases Classical.em (Covered P Q R) with h|h
  · exact Or.inl h
  obtain ⟨i,hi⟩ := Classical.not_forall.mp h
  by_cases hp : P i = true
  · by_cases hq : Q i = true
    · cases hr : R i with
      | false => exact Or.inr ⟨i,hp,hq,hr⟩
      | true => exact False.elim (hi (fun _ _ => hr))
    · exact False.elim (hi (fun _ q => False.elim (hq q)))
  · exact False.elim (hi (fun p _ => False.elim (hp p)))

/-- Exactly the tree shapes force a joint draw for every valid triple. -/
theorem shape_iff : Guarantee P Q R ↔ Tree P Q R :=
  shape_of_split (classify (arbitrary_test P Q R) (arbitrary_test Q R P) (arbitrary_test R P Q))

/-- The same shapes force every reported row to survive in some joint draw. -/
theorem extend_iff : FullGuarantee P Q R ↔ Tree P Q R :=
  ⟨fun g => shape_iff.mp (guarantee_of_full g), full_of_tree⟩

theorem failure_iff : Failure P Q R ↔ Triangle P Q R :=
  failure_of_split (classify (arbitrary_test P Q R) (arbitrary_test Q R P) (arbitrary_test R P Q))

end Shape
