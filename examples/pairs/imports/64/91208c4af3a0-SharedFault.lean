import Cases7

namespace SharedFault
open SevenDesk SevenDesk.Site CutPairs Cases7

abbrev Tag := List Bool
abbrev Label := Bool → Row → Tag

def errors : Tag → Tag → ℕ
  | a::xs,b::ys => (if a=b then 0 else 1)+errors xs ys
  | _,_ => 0

def fits (x : Row) (q : ℤ) (bits sent : Tag) (b : Bool) (y : Row) :=
  possible x q b y ∧ bits.length=sent.length ∧ errors bits sent≤1 ∧
    (0<errors bits sent → displayed x q b y)

def want (k : ℕ) (b : Bool) (y : Row) (c : Bool) (z : Row) :=
  geometry y z ∧ (2≤k → answer b y=answer c z) ∧ (3≤k → b=c)
def succeeds (k n : ℕ) (label : Label) :=
  (∀ b y, (label b y).length=n) ∧
  ∀ x q bits b y c z, realized y → realized z →
    fits x q bits (label b y) b y → fits x q bits (label c z) c z → want k b y c z
def enough (k n : ℕ) := ∃ f, succeeds k n f
def repeatBit (n : ℕ) : Label := fun b _ => List.replicate n b

variable {k n : ℕ} {x y z : Row} {b c : Bool} {q : ℤ}

lemma split_cost (bits : Tag) (n : ℕ) (size : bits.length=n) (diff : b≠c) :
    errors bits (List.replicate n b)+errors bits (List.replicate n c)=n := by
  subst n
  induction bits with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.length_cons,List.replicate_succ,errors]
    cases a <;> cases b <;> cases c <;> simp_all <;> omega

theorem intact (a : possible x q b y) (e : total x=0) : y=x := by
  obtain ⟨i,eq,_⟩ := restore a
  rw [eq]
  funext j
  simp [bump,e]

theorem together {bits : Tag} (pos : 1≤k) (budget : k≤n)
    (first : fits x q bits (List.replicate n b) b y)
    (other : fits x q bits (List.replicate n c) c z) : want k b y c z := by
  obtain ⟨a,l,r,t⟩ := first
  obtain ⟨h,_,s,u⟩ := other
  rw [List.length_replicate] at l
  by_cases same : b=c
  · subst c
    rw [unique a h]
    exact ⟨fun _ _ => rfl,fun _ => rfl,fun _ => rfl⟩
  have sum := split_cost bits n l same
  have e : total x=0 := by
    by_cases paid : 0<errors bits (List.replicate n b)
    · rw [(t paid).1]
      exact a.1
    rw [(u (by omega)).1]
    exact h.1
  have eq := (intact a e).trans (intact h e).symm
  exact ⟨fun j _ => congrFun eq j,fun _ => (t (by omega)).2.symm.trans (u (by omega)).2,
    fun _ => False.elim (by omega)⟩

theorem repeated (pos : 1≤k) (budget : k≤n) : succeeds k n (repeatBit n) :=
  ⟨fun _ _ => List.length_replicate,fun _ _ _ _ _ _ _ _ _ a b => together pos budget a b⟩

lemma self (bits : Tag) : errors bits bits=0 := by
  induction bits <;> simp_all [errors]

lemma cheap (v w : Tag) : errors v w ≤ w.length := by
  induction w generalizing v with
  | nil => cases v <;> simp [errors]
  | cons a w ih =>
    cases v with
    | nil => simp [errors]
    | cons b v =>
      simp only [errors,List.length_cons]
      have := ih v
      split <;> omega

lemma middle (v w : Tag) (le : v.length=w.length) (hi : w.length≤2) :
    ∃ t : Tag, t.length=w.length ∧ errors t v≤1 ∧ errors t w≤1 := by
  cases v with
  | nil =>
    exact ⟨w,rfl,by cases w <;> simp [errors],by rw [self];decide⟩
  | cons a v =>
    cases w with
    | nil => simp at le
    | cons b w =>
      refine ⟨a::w,rfl,?_,?_⟩
      · have := cheap w v
        simp only [errors,ite_true]
        simp only [List.length_cons] at le hi
        omega
      · simp only [errors,self];split <;> omega

lemma sound_tag (bits : Tag) (a : possible x q b y) :
    fits x q bits bits b y :=
  ⟨a,rfl,by rw [self];decide,fun e => False.elim (by rw [self] at e;omega)⟩

lemma quiet (bits sent : Tag) (l : bits.length=sent.length) (p : errors bits sent≤1)
    (e : total x=0) (s : q=answer b x) : fits x q bits sent b x :=
  ⟨⟨e,Or.inl rfl⟩,l,p,fun _ => ⟨rfl,s⟩⟩

theorem first {f : Label} (ok : succeeds k n f) : 1≤n := by
  by_contra! bad
  have empty (b y) : f b y=[] := List.eq_nil_of_length_eq_zero (by rw [ok.1];omega)
  have e := (ok.2 received 797 [] false (rival false) true (rival true) vectors.1 vectors.2.1
    (by rw [empty]; exact sound_tag [] (allowed false))
    (by rw [empty]; exact sound_tag [] (allowed true))).1 ab (by decide)
  exact (by decide : (24:ℤ)≠22) e

theorem second {f : Label} (ok : succeeds k n f) (level : 2≤k) : 2≤n := by
  by_contra! bad
  have a : possible Cases7.porch 783 false Cases7.porch :=
    ⟨balanced _,Or.inl rfl⟩
  have use := sound_tag (f false Cases7.porch) a
  have pay := quiet (x:=Cases7.porch) (b:=true) (q:=783) (f false Cases7.porch) (f true Cases7.porch)
    (by rw [ok.1,ok.1]) (by apply (cheap _ _).trans;rw [ok.1];omega) (balanced _) rfl
  have ne := (ok.2 _ _ _ _ _ _ _ vectors.1 vectors.1 use pay).2.1 level
  exact (by decide : (797:ℤ)≠783) ne

theorem third {f : Label} (ok : succeeds k n f) (level : 3≤k) : 3≤n := by
  by_contra! bad
  obtain ⟨bits,sz,h,t⟩ := middle (f false equalQ) (f true equalQ)
    (by rw [ok.1,ok.1]) (by rw [ok.1];omega)
  have a := quiet (x:=equalQ) (b:=false) (q:=765) bits _
    (by rw [sz,ok.1,ok.1]) h (balanced _) rfl
  have y := quiet (x:=equalQ) (b:=true) (q:=765) bits _ sz t (balanced _) rfl
  exact Bool.false_ne_true ((ok.2 _ _ _ _ _ _ _ vectors.2.2 vectors.2.2 a y).2.2 level)

theorem price (lo : 1≤k) (hi : k≤3) : enough k n ↔ k≤n := by
  constructor
  · rintro ⟨f,h⟩
    have := first h
    have := second h
    have := third h
    omega
  · exact fun e => ⟨_,repeated lo e⟩

end SharedFault
