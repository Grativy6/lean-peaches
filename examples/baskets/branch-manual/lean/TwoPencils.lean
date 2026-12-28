import LineItems

/-! Count paths on 2k+1 drawers, in row order and up to permutation of blocks. -/
namespace TwoPencils
open RunNames LineItems

abbrev Row := List Nat
abbrev Book := List Row
def allRows (p : Row → Prop) := ∀ r,p r
def member (v : Book) (r : Row) := r ∈ v
def unique (v : Book) := v.Nodup
def size (v : Book) := v.length
def mass (r : Row) := r.sum
def oddCount : Row → Nat
  | [] => 0
  | x::r => x%2 + oddCount r
def stamp : Row → Nat
  | [] => 0
  | x::r => (if x%2=1 then x else 0) + stamp r
def legal (order : Bool) (d : Nat) : Row → Bool
  | [] => true
  | x::r => decide (d≤x) && legal order (if order then x else d) r
def raise (d : Nat) : Row → Row
  | [] => []
  | x::r => (d+x)::r
def words : Nat → Book
  | 0 => [[]]
  | n+1 => (words n).map (List.cons 1) ++ (if n=0 then [] else (words n).map (raise 1))
def selectRows (v : Book) (test : Row → Bool) := v.filter test
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib (n+1)+fib n
def addUp (f : View) : Nat → Nat
  | 0 => 0
  | i+1 => addUp f i + f i
def under (i j : Nat) := decide (i<j)
def minus (i j : Nat) := i-j
def times (i j : Nat) := i*j
def insertAt (v : Nat) : Row → Row
  | [] => [v]
  | x::r => if x<v then x::insertAt v r else v::x::r
def doubleAll (r : Row) := r.map (fun x => 2*x)
def evenHalf : Row → Row
  | [] => []
  | x::r => if x%2=1 then evenHalf r else x/2 :: evenHalf r
def equalRow (r t : Row) := r=t
def residue (i j : Nat) := i%j
def Counted (p : Row → Prop) (n : Nat) : Prop :=
  ∃ v : Book, v.Nodup ∧ v.length=n ∧ ∀ r, r∈v ↔ p r
def Lead (x : Nat) : Row → Prop
  | [] => False
  | y::_ => x≤y
def bad (k : Nat) (r : Row) := mass r=2*k+1 ∧ legal false 2 r=true ∧ oddCount r=1
def copies (v : Nat) : Row → Nat
  | [] => 0
  | x::r => (if x=v then 1 else 0)+copies v r
def sorted : Row → Row
  | [] => []
  | x::r => insertAt x (sorted r)
abbrev Grid := Nat → View
def allGrids (p : Grid → Prop) := ∀ f,p f

def Forms : Bool → Nat → Nat → Book :=
fun o d m => selectRows (words m) (legal o d)

def Part : Nat → Nat :=
fun m => size (Forms lit one m)

def Raw : Bool → Nat → Nat :=
fun o m => size (Forms o two m)

def Room : Nat → Nat :=
fun k => successor (times two k)

def AnyRow : Bool → Nat → Row → Prop :=
fun o m r => both (eqN (mass r) m) (eqB (legal o two r) lit)

def Eligible : Bool → Nat → Row → Prop :=
fun o k r => both (AnyRow o (Room k) r) (leN three (oddCount r))

def Wins : Bool → Nat → Book :=
fun o k => selectRows (Forms o two (Room k)) (fun r => under two (oddCount r))

def Lone : Bool → Nat → Book :=
fun o k => selectRows (Forms o two (Room k)) (fun r => sameN (oddCount r) one)

def Rejected : Bool → Nat → Nat :=
fun o k => size (Lone o k)

def Manuals : Nat → Nat :=
fun k => size (Wins lit k)

def Layouts : Nat → Nat :=
fun k => size (Wins off k)

def Suffix : Nat → Nat :=
fun k => addUp Part k

def Shapes : Nat → Nat :=
fun k => minus (minus (Part (Room k)) (Part (times two k))) (Suffix k)

def Orders : Nat → Nat :=
fun k => minus (fib (times two k)) (times (successor k) (power (minus k two)))

def Hole : Nat → Nat → Row → Prop :=
fun k j r => both (member (Lone lit k) r)
    (eqN (stamp r) (Room (minus k j)))

def Make : Nat → Nat → Row → Row :=
fun k j r => insertAt (Room (minus k j)) (doubleAll r)

def Reorder : Row → Row → Prop :=
fun r t => allN (fun i => eqN (copies i r) (copies i t))

def Column : Nat → Nat → Nat :=
fun m d => size (Forms lit d m)

def Cell : Grid → Nat → Nat → Prop :=
fun g m d => both (implies (eqN m zero) (eqN (g m d) one))
  (implies (ltN zero m) (both (implies (ltN m d) (eqN (g m d) zero))
    (implies (leN d m) (eqN (g m d) (addN (g m (successor d)) (g (minus m d) d))))))

def Table : Nat → Grid → Prop :=
fun n g => allN (fun m => allN (fun d => implies (leN m n)
  (implies (ltN zero d) (implies (leN d (successor n)) (Cell g m d)))))

def ReadCount : Nat → Grid → Nat :=
fun k g => minus (minus (g (Room k) one) (g (times two k) one))
  (addUp (fun j => g j one) k)

def WordLaw : Prop :=
allN (fun m => allRows (fun r =>
  iffP (member (words m) r)
    (both (eqN (mass r) m) (eqB (legal off one r) lit))))

def DistinctLaw : Prop :=
allN (fun m =>
  unique (words m))

def DividerLaw : Prop :=
allN (fun m =>
  eqN (size (words (successor m))) (power m))

def ListLaw : Prop :=
allB (fun o => allN (fun k => allRows (fun r =>
  iffP (member (Wins o k) r) (Eligible o k r))))

def OnceLaw : Prop :=
allB (fun o => allN (fun k =>
  unique (Wins o k)))

def ParityLaw : Prop :=
allRows (fun r =>
  eqN (residue (oddCount r) two) (residue (mass r) two))

def SplitLaw : Prop :=
allB (fun o => allN (fun k =>
  eqN (Raw o (Room k)) (addN (size (Wins o k)) (Rejected o k))))

def UnitLaw : Prop :=
allN (fun m =>
  eqN (Part (successor m)) (addN (Part m) (Raw lit (successor m))))

def PathLaw : Prop :=
allN (fun m =>
  eqN (Raw off (successor m)) (fib m))

def OddStepLaw : Prop :=
allN (fun k =>
  eqN (Rejected off (successor k))
    (addN (times two (Rejected off k)) (size (words k))))

def MarkedLaw : Prop :=
allN (fun k =>
  implies (leN two k) (eqN (Rejected off k)
    (times (successor k) (power (minus k two)))))

def InsertLaw : Prop :=
allN (fun k => allN (fun j => allRows (fun r =>
  implies (ltN j k) (implies (member (Forms lit one j) r)
    (both (Hole k j (Make k j r)) (equalRow (evenHalf (Make k j r)) r))))))

def RemoveLaw : Prop :=
allN (fun k => allN (fun j => allRows (fun r =>
  implies (ltN j k) (implies (Hole k j r)
    (both (member (Forms lit one j) (evenHalf r)) (equalRow (Make k j (evenHalf r)) r))))))

def OddSumLaw : Prop :=
allN (fun k =>
  eqN (Rejected lit k) (Suffix k))

def FamilyLaw : Prop :=
allN (fun k =>
  eqN (Manuals k) (Shapes k))

def OrderLaw : Prop :=
allN (fun k =>
  implies (leN two k) (eqN (Layouts k) (Orders k)))

def TagLaw : Prop :=
allN (fun k => allN (fun b =>
  iffP (CanLabel (Manuals k) (power b)) (leN (Shapes k) (power b))))

def CanonicalLaw : Prop :=
allN (fun k => allRows (fun r =>
  implies (member (Wins off k) r)
    (both (member (Wins lit k) (sorted r)) (Reorder r (sorted r)))))

def RigidLaw : Prop :=
allN (fun k => allRows (fun r => allRows (fun t =>
  implies (member (Wins lit k) r) (implies (member (Wins lit k) t)
    (implies (Reorder r t) (equalRow r t))))))

def QuotientLaw : Prop :=
allN (fun k => allRows (fun r => allRows (fun t =>
  implies (member (Wins off k) r) (implies (member (Wins off k) t)
    (iffP (equalRow (sorted r) (sorted t)) (Reorder r t))))))

def ReturnLaw : Prop :=
allN (fun k => allRows (fun r =>
  implies (member (Wins lit k) r)
    (both (member (Wins off k) r) (equalRow (sorted r) r))))

def CoinLaw : Prop :=
allN (fun m => allN (fun d =>
  implies (ltN zero d) (implies (leN d m)
    (eqN (Column m d) (addN (Column m (successor d)) (Column (minus m d) d))))))

def TableLaw : Prop :=
allN (fun n =>
  Table n Column)

def CellLaw : Prop :=
allN (fun n => allGrids (fun g => allN (fun m => allN (fun d =>
  implies (Table n g) (implies (leN m n) (implies (ltN zero d)
      (implies (leN d (successor n)) (eqN (g m d) (Column m d)))))))))

def ReadLaw : Prop :=
allN (fun k => allGrids (fun g =>
  implies (Table (Room k) g) (eqN (Manuals k) (ReadCount k g))))



private theorem mass_step (x : Nat) (r : Row) : mass (x::r)=x+mass r := List.sum_cons

private theorem legal_step (o : Bool) (d x : Nat) (r : Row) :
    legal o d (x::r)=true ↔ d≤x ∧ legal o (if o then x else d) r=true := by
  simp [legal]

private theorem good_down {o : Bool} {d : Nat} {r : Row}
    (h : legal o d r=true) (p : 1≤d) : legal false 1 r=true := by
  induction r generalizing d with
  | nil => rfl
  | cons x t ih =>
    rw [legal_step] at h ⊢
    exact ⟨Nat.le_trans p h.1,ih h.2 (by split <;> omega)⟩

private theorem nonempty_row {m : Nat} {r : Row} (p : mass r=m) (h : 0<m) :
    ∃ x t, r=x::t := by
  cases r with
  | nil => change 0=m at p;omega
  | cons x r => exact ⟨x,r,rfl⟩

private theorem map_ok (f : Row → Row) (inj : ∀ a b,f a=f b → a=b)
    {v : Book} (p : v.Nodup) : (v.map f).Nodup := by
  induction v with
  | nil => exact List.nodup_nil
  | cons a w ih =>
    rw [List.nodup_cons] at p
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih p.2⟩
    intro h
    obtain ⟨b,hb,e⟩ := List.mem_map.mp h
    exact p.1 ((inj b a e) ▸ hb)

private theorem word_step (n : Nat) :
    words (n+1)=(words n).map (List.cons 1) ++
      (if n=0 then [] else (words n).map (raise 1)) := rfl

theorem word_law : WordLaw := by
  intro n r
  unfold iffP member both eqN eqB one off lit
  induction n generalizing r with
  | zero =>
    cases r with
    | nil => simp [words,mass,legal]
    | cons x t =>
      rw [words,legal_step,mass_step]
      constructor
      · intro bad;simp at bad
      · rintro ⟨l,h,_⟩;omega
  | succ n ih =>
    rw [word_step,List.mem_append,List.mem_map]
    constructor
    · rintro (⟨u,h,rfl⟩|h)
      · obtain ⟨v,p⟩ := (ih _).mp h
        rw [mass_step,legal_step]
        exact ⟨by omega,Nat.le_refl _,p⟩
      · split at h
        · contradiction
        · rename_i nz
          obtain ⟨u,y,rfl⟩ := List.mem_map.mp h
          obtain ⟨e,p⟩ := (ih _).mp y
          obtain ⟨x,t,rfl⟩ := nonempty_row e (by omega)
          rw [mass_step] at e
          rw [legal_step] at p
          rw [raise,mass_step,legal_step]
          exact ⟨by omega,by omega,p.2⟩
    · rintro ⟨e,p⟩
      obtain ⟨x,t,rfl⟩ := nonempty_row e (by omega)
      rw [mass_step] at e
      rw [legal_step] at p
      by_cases l : x=1
      · subst x;exact .inl ⟨t,(ih _).mpr ⟨by omega,p.2⟩,rfl⟩
      · right
        rw [ite_eq_right (show n≠0 by omega),List.mem_map]
        refine ⟨(x-1)::t,(ih _).mpr ?_,?_⟩
        · rw [mass_step,legal_step];exact ⟨by omega,by omega,p.2⟩
        · rw [raise,show 1+(x-1)=x by omega]

theorem distinct_law : DistinctLaw := by
  intro n
  unfold unique
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [word_step,List.nodup_append]
    refine ⟨map_ok _ (by intro a b e;exact (List.cons.inj e).2) ih,?_,?_⟩
    · split
      · simp
      · exact map_ok _ (by intro a b e;cases a <;> cases b <;> simp_all [raise]) ih
    · intro a x b y eq
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp x
      split at y
      · contradiction
      · obtain ⟨v,h,rfl⟩ := List.mem_map.mp y
        have e : legal false 1 v=true := ((word_law _ _).mp h).2
        cases v with
        | nil => contradiction
        | cons i v =>
          rw [legal_step] at e
          rw [raise] at eq
          have l := (List.cons.inj eq).1
          omega

theorem divider_law : DividerLaw := by
  intro m
  change (words (m+1)).length=2^m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [word_step (m+1),ite_eq_right (Nat.succ_ne_zero _),List.length_append,
        List.length_map,List.length_map,ih,Nat.pow_succ,Nat.mul_two]

private theorem card_unique {p : Row → Prop} {a b : Nat} (u : Counted p a) (v : Counted p b) :
    a=b := by
  obtain ⟨s,x,rfl,h⟩ := u
  obtain ⟨t,y,rfl,g⟩ := v
  exact Nat.le_antisymm
    (x.length_le_of_subset (fun i l => (g i).mpr ((h i).mp l)))
    (y.length_le_of_subset (fun i l => (h i).mpr ((g i).mp l)))

private theorem card_map {p q : Row → Prop} {m : Nat} (f : Row → Row)
    (h : Counted p m) (push : ∀ r,p r → q (f r))
    (inj : ∀ r s,p r → p s → f r=f s → r=s)
    (pull : ∀ r,q r → ∃ s,p s ∧ f s=r) : Counted q m := by
  obtain ⟨v,d,rfl,ok⟩ := h
  have nodup (xs : Book) (a : xs.Nodup) (k : ∀ r,r∈xs → p r) : (xs.map f).Nodup := by
    induction xs with
    | nil => exact List.nodup_nil
    | cons r t ih =>
      rw [List.nodup_cons] at a
      rw [List.map_cons,List.nodup_cons]
      have rest (w) (l : w ∈ t) := k w (List.mem_cons_of_mem _ l)
      refine ⟨?_,ih a.2 rest⟩
      intro b
      obtain ⟨s,hs,g⟩ := List.mem_map.mp b
      have e := inj s r (rest s hs) (k r (List.mem_cons_self ..)) g
      exact a.1 (e ▸ hs)
  refine ⟨v.map f,nodup v d (fun r => (ok r).mp),List.length_map f,?_⟩
  intro r
  rw [List.mem_map]
  constructor
  · rintro ⟨s,l,rfl⟩
    exact push _ ((ok _).mp l)
  · intro l
    obtain ⟨s,k,rfl⟩ := pull _ l
    exact ⟨s,(ok _).mpr k,rfl⟩

private theorem card_plus {p q t : Row → Prop} {a b : Nat}
    (left : Counted p a) (right : Counted q b) (sep : ∀ r,p r → q r → False)
    (bothWays : ∀ r,t r ↔ p r ∨ q r) : Counted t (a+b) := by
  obtain ⟨v,d,rfl,h⟩ := left
  obtain ⟨w,e,rfl,g⟩ := right
  refine ⟨v++w,List.nodup_append.mpr ⟨d,e,?_⟩,List.length_append,?_⟩
  · rintro i hi j hj rfl
    exact sep i ((h i).mp hi) ((g i).mp hj)
  · intro i;rw [List.mem_append,h,g,bothWays]

private theorem to_forms {o : Bool} {d n : Nat} {r : Row} (l : 1≤d) :
    r∈Forms o d n ↔ mass r=n ∧ legal o d r=true := by
  unfold Forms selectRows
  rw [List.mem_filter]
  exact ⟨fun ⟨w,h⟩ => ⟨((word_law _ _).mp w).1,h⟩,
    fun ⟨e,h⟩ => ⟨(word_law _ _).mpr ⟨e,good_down h l⟩,h⟩⟩

private theorem form_distinct (o : Bool) (d n : Nat) : (Forms o d n).Nodup :=
  List.Nodup.sublist (List.filter_sublist ..) (distinct_law n)

private theorem valid_count (o : Bool) (n : Nat) : Counted (AnyRow o n) (Raw o n) :=
  ⟨Forms o two n,form_distinct _ _ _,rfl,fun _ => to_forms (by decide : 1≤2)⟩

private theorem partition_count (n : Nat) :
    Counted (fun r => mass r=n ∧ legal true 1 r=true) (Part n) :=
  ⟨Forms lit one n,form_distinct _ _ _,rfl,fun _ => to_forms (Nat.le_refl _)⟩

theorem list_law : ListLaw := by
  intro o k r
  unfold iffP member Wins selectRows Eligible both AnyRow eqN leN eqB under lit two three
  rw [List.mem_filter,to_forms (by decide : 1≤2),decide_eq_true_iff]
  rfl

theorem once_law : OnceLaw := by
  intro o k
  exact List.Nodup.sublist (List.filter_sublist ..) (form_distinct _ _ _)

theorem parity_law : ParityLaw := by
  intro r
  unfold eqN residue two
  induction r with
  | nil => rfl
  | cons x t ih => rw [oddCount,mass_step];omega

private theorem to_lone {o : Bool} {k : Nat} {r : Row} :
    r∈Lone o k ↔ AnyRow o (Room k) r ∧ oddCount r=1 := by
  unfold Lone selectRows AnyRow both eqN eqB lit two sameN one
  rw [List.mem_filter,to_forms (by decide : 1≤2),decide_eq_true_iff]

private theorem lone_count (o : Bool) (k : Nat) :
    Counted (fun r => AnyRow o (Room k) r ∧ oddCount r=1) (Rejected o k) :=
  ⟨Lone o k,List.Nodup.sublist (List.filter_sublist ..) (form_distinct _ _ _),rfl,fun _ => to_lone⟩

theorem split_law : SplitLaw := by
  intro o k
  have win : Counted (Eligible o k) (size (Wins o k)) :=
    ⟨Wins o k,once_law _ _,rfl,fun _ => list_law _ _ _⟩
  apply card_unique (valid_count o (Room k))
  apply card_plus win (lone_count o k)
  · rintro r ⟨_,q⟩ ⟨_,p⟩
    change 3≤oddCount r at q
    omega
  · intro r
    have h : oddCount r%2=mass r%2 := parity_law r
    change AnyRow o (Room k) r ↔
      (AnyRow o (Room k) r ∧ 3≤oddCount r) ∨ AnyRow o (Room k) r ∧ oddCount r=1
    constructor
    · intro e
      have a : mass r=2*k+1 := e.1
      by_cases p : 3≤oddCount r
      · exact .inl ⟨e,p⟩
      · exact .inr ⟨e,by omega⟩
    · rintro (⟨e,_⟩|⟨e,_⟩) <;> exact e

theorem unit_law : UnitLaw := by
  intro m
  let headUnit := fun r : Row => ∃ t : Row,mass t=m ∧ legal true 1 t=true ∧ r=1::t
  have w : Counted headUnit (Part m) := by
    apply card_map (List.cons 1) (partition_count m)
    · exact fun t h => ⟨t,h.1,h.2,rfl⟩
    · exact fun _ _ _ _ e => (List.cons.inj e).2
    · rintro r ⟨t,p,h,rfl⟩
      exact ⟨t,⟨p,h⟩,rfl⟩
  apply card_unique (partition_count (m+1))
  apply card_plus w (valid_count true (m+1))
  · rintro r ⟨t,_,_,rfl⟩ v
    have l : 2≤1 := ((legal_step true 2 1 t).mp v.2).1
    omega
  · intro r
    change (mass r=m+1 ∧ legal true 1 r=true) ↔ headUnit r ∨
      mass r=m+1 ∧ legal true 2 r=true
    constructor
    · rintro ⟨e,h⟩
      obtain ⟨x,t,rfl⟩ := nonempty_row e (by omega)
      rw [legal_step] at h
      by_cases u : x=1
      · subst x;rw [mass_step] at e
        exact .inl ⟨t,by omega,h.2,rfl⟩
      · exact .inr ⟨e,(legal_step _ _ _ _).mpr ⟨by omega,h.2⟩⟩
    · rintro (⟨t,e,h,rfl⟩ | ⟨e,h⟩)
      · rw [mass_step,legal_step]
        exact ⟨by omega,Nat.le_refl _,h⟩
      · obtain ⟨x,t,rfl⟩ := nonempty_row e (by omega)
        rw [legal_step] at h
        exact ⟨e,(legal_step _ _ _ _).mpr ⟨by omega,h.2⟩⟩

private theorem path_step (m : Nat) :
    Raw false (m+3)=Raw false (m+2)+Raw false (m+1) := by
  let big := fun r : Row => ∃ x t,r=x::t ∧ 3≤x ∧ mass r=m+3 ∧ legal false 2 t=true
  let pair := fun r : Row => ∃ t,r=2::t ∧ AnyRow false (m+1) t
  have a : Counted big (Raw false (m+2)) := by
    apply card_map (raise 1) (valid_count false (m+2))
    · intro r h
      change mass r=m+2 ∧ legal false 2 r=true at h
      obtain ⟨x,t,rfl⟩ := nonempty_row h.1 (by omega)
      rw [mass_step,legal_step] at h
      refine ⟨1+x,t,rfl,by omega,?_,h.2.2⟩
      rw [raise,mass_step];omega
    · intro r s _ _ e;cases r <;> cases s <;> simp_all [raise]
    · rintro _ ⟨x,t,rfl,k,h,q⟩
      rw [mass_step] at h
      refine ⟨(x-1)::t,?_,?_⟩
      · change mass _=m+2 ∧ legal false 2 _=true
        rw [mass_step,legal_step];exact ⟨by omega,by omega,q⟩
      · rw [raise,show 1+(x-1)=x by omega]
  have b : Counted pair (Raw false (m+1)) := by
    apply card_map (List.cons 2) (valid_count false (m+1))
    · exact fun t h => ⟨t,rfl,h⟩
    · exact fun _ _ _ _ e => (List.cons.inj e).2
    · rintro r ⟨t,rfl,h⟩;exact ⟨t,h,rfl⟩
  apply card_unique (valid_count false (m+3))
  apply card_plus a b
  · rintro _ ⟨x,t,rfl,l,_⟩ ⟨u,e,_⟩
    have v := (List.cons.inj e).1;omega
  · intro r
    change (mass r=m+3 ∧ legal false 2 r=true) ↔ _
    constructor
    · rintro ⟨e,h⟩
      obtain ⟨x,t,rfl⟩ := nonempty_row e (by omega)
      rw [legal_step] at h
      by_cases u : x=2
      · subst x;rw [mass_step] at e
        exact .inr ⟨t,rfl,show mass t=m+1 by omega,h.2⟩
      · exact .inl ⟨x,t,rfl,by omega,e,h.2⟩
    · rintro (⟨x,t,rfl,l,e,q⟩|⟨t,rfl,h⟩)
      · exact ⟨e,(legal_step _ _ _ _).mpr ⟨by omega,q⟩⟩
      · change mass t=m+1 ∧ legal false 2 t=true at h
        rw [mass_step,legal_step];exact ⟨by omega,by omega,h.2⟩

theorem path_law : PathLaw := by
  intro m
  unfold eqN off successor
  suffices ∀ n,Raw false (n+1)=fib n ∧ Raw false (n+2)=fib (n+1) from (this m).1
  intro n
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    change Raw false (n+3)=fib (n+2)
    rw [path_step,fib,ih.1,ih.2]

private theorem double_info (r : Row) :
    mass (doubleAll r)=2*mass r ∧ oddCount (doubleAll r)=0 ∧
      stamp (doubleAll r)=0 ∧ evenHalf (doubleAll r)=r := by
  induction r with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons x t ih =>
    change mass ((2*x)::doubleAll t)=2*mass (x::t) ∧ oddCount ((2*x)::doubleAll t)=0 ∧
      stamp ((2*x)::doubleAll t)=0 ∧ evenHalf ((2*x)::doubleAll t)=x::t
    have u : 2*x%2≠1 := by omega
    rw [mass_step,mass_step x,oddCount,stamp,evenHalf,ite_eq_right u,ite_eq_right u,ih.2.2.2]
    have h : 2*x/2=x := by omega
    rw [h]
    exact ⟨by omega,by omega,by omega,rfl⟩

private theorem double_valid (r : Row) (o : Bool) (d : Nat) :
    legal o (2*d) (doubleAll r)=true ↔ legal o d r=true := by
  induction r generalizing d with
  | nil => exact Iff.rfl
  | cons x t ih =>
    change legal o (2*d) ((2*x)::doubleAll t)=true ↔ _
    rw [legal_step,legal_step o d]
    exact and_congr (by omega : 2*d≤2*x ↔ d≤x) (by cases o <;> exact ih _)

private theorem all_even {r : Row} (u : oddCount r=0) :
    doubleAll (evenHalf r)=r ∧ stamp r=0 := by
  induction r with
  | nil => exact ⟨rfl,rfl⟩
  | cons x t ih =>
    rw [oddCount] at u
    obtain ⟨e,s⟩ := ih (by omega)
    have p : x%2≠1 := by omega
    rw [evenHalf,ite_eq_right p,stamp,ite_eq_right p,s]
    change 2*(x/2)::doubleAll (evenHalf t)=x::t ∧ 0+0=0
    rw [e,show 2*(x/2)=x by omega]
    exact ⟨rfl,rfl⟩

private theorem bad_count (k : Nat) : Counted (bad k) (Rejected off k) := by
  obtain ⟨v,w,z,u⟩ := lone_count off k
  refine ⟨v,w,z,?_⟩
  intro r
  rw [u]
  exact and_assoc

private theorem bad_big (k : Nat) : Counted (fun r => bad (k+1) r ∧ Lead 4 r) (Rejected off k) := by
  apply card_map (raise 2) (bad_count k)
  · rintro r ⟨a,b,c⟩
    obtain ⟨x,t,rfl⟩ := nonempty_row a (by omega)
    rw [mass_step] at a
    rw [legal_step] at b
    rw [oddCount] at c
    rw [raise]
    unfold bad
    rw [mass_step,legal_step,oddCount,Lead]
    exact ⟨⟨by omega,⟨by omega,b.2⟩,by omega⟩,by omega⟩
  · intro r s _ _ e;cases r <;> cases s <;> simp_all [raise]
  · rintro r ⟨⟨a,b,c⟩,p⟩
    obtain ⟨x,t,rfl⟩ := nonempty_row a (by omega)
    rw [mass_step] at a
    rw [legal_step] at b
    rw [oddCount] at c
    rw [Lead] at p
    refine ⟨(x-2)::t,?_,?_⟩
    · unfold bad
      rw [mass_step,legal_step,oddCount]
      exact ⟨by omega,⟨by omega,b.2⟩,by omega⟩
    · rw [raise,show 2+(x-2)=x by omega]

private theorem bad_two (k : Nat) : Counted (fun r => bad (k+1) r ∧ ¬ Lead 3 r) (Rejected off k) := by
  apply card_map (List.cons 2) (bad_count k)
  · rintro r ⟨a,b,c⟩
    unfold bad
    rw [mass_step,legal_step,oddCount,Lead]
    exact ⟨⟨by omega,⟨by omega,b⟩,by omega⟩,by omega⟩
  · exact fun _ _ _ _ e => (List.cons.inj e).2
  · rintro r ⟨⟨a,b,c⟩,p⟩
    obtain ⟨x,t,rfl⟩ := nonempty_row a (by omega)
    rw [mass_step] at a
    rw [legal_step] at b
    rw [oddCount] at c
    rw [Lead] at p
    have e : x=2 := by omega
    subst x
    exact ⟨t,⟨by omega,b.2,by omega⟩,rfl⟩

private theorem bad_three (k : Nat) :
    Counted (fun r => bad (k+1) r ∧ Lead 3 r ∧ ¬ Lead 4 r) (size (words k)) := by
  have w : Counted (fun r => mass r=k ∧ legal false 1 r=true) (size (words k)) :=
    ⟨words k,distinct_law _,rfl,fun _ => word_law _ _⟩
  apply card_map (fun r => 3::doubleAll r) w
  · rintro r ⟨a,b⟩
    have t := double_info r
    unfold bad
    rw [mass_step,legal_step,oddCount,Lead,Lead]
    exact ⟨⟨by omega,⟨by omega,(double_valid r false 1).mpr b⟩,by omega⟩,by omega,by omega⟩
  · intro r s _ _ e
    have t := congrArg evenHalf (List.cons.inj e).2
    rw [(double_info r).2.2.2,(double_info s).2.2.2] at t
    exact t
  · rintro r ⟨⟨a,b,c⟩,p,q⟩
    obtain ⟨x,t,rfl⟩ := nonempty_row a (by omega)
    rw [mass_step] at a
    rw [legal_step] at b
    rw [oddCount] at c
    rw [Lead] at p q
    have e : x=3 := by omega
    subst x
    have u := (all_even (r:=t) (by omega)).1
    have d := (double_info (evenHalf t)).1
    rw [u] at d
    refine ⟨evenHalf t,⟨by omega,(double_valid _ false 1).mp ?_⟩,?_⟩
    · rw [u];exact b.2
    · rw [u]

theorem odd_step_law : OddStepLaw := by
  intro k
  have a : Counted (fun r => bad (k+1) r ∧ ¬ Lead 4 r)
      (Rejected off k + size (words k)) := by
    apply card_plus (bad_two k) (bad_three k)
    · exact fun _ l u => l.2 u.2.1
    · intro r
      cases r with
      | nil => simp [Lead]
      | cons x t =>
        rw [Lead,Lead]
        constructor
        · rintro ⟨e,h⟩
          by_cases l : 3≤x
          · exact .inr ⟨e,l,h⟩
          · exact .inl ⟨e,l⟩
        · rintro (⟨e,l⟩ | ⟨e,_,l⟩) <;> exact ⟨e,by omega⟩
  have sum : Counted (bad (k+1)) (Rejected off k + (Rejected off k + size (words k))) := by
    apply card_plus (bad_big k) a
    · exact fun _ v u => u.2 v.2
    · intro r;exact ⟨fun h => by
        by_cases e : Lead 4 r
        · exact .inl ⟨h,e⟩
        · exact .inr ⟨h,e⟩, by rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h⟩
  have e := card_unique (bad_count (k+1)) sum
  unfold eqN addN times two successor;omega

theorem marked_law : MarkedLaw := by
  intro k l
  change 2≤k at l
  suffices ∀ n, Rejected off (n+2)=(n+3)*2^n by
    change Rejected off k=(k+1)*2^(k-2)
    have h := this (k-2)
    rw [show k-2+2=k by omega,show k-2+3=k+1 by omega] at h
    exact h
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    have step : Rejected off (n+2+1)=2*Rejected off (n+2)+size (words (n+2)) := odd_step_law (n+2)
    have w : size (words (n+2))=2^(n+1) := divider_law (n+1)
    change Rejected off (n+2+1)=(n+1+3)*2^(n+1)
    rw [step,ih,w,Nat.pow_succ]
    grind

theorem order_law : OrderLaw := by
  intro k l
  have w : Raw off (Room k)=size (Wins off k)+Rejected off k := split_law off k
  have t : Raw off (Room k)=fib (2*k) := path_law (2*k)
  have s : Rejected off k=(k+1)*2^(k-2) := marked_law k l
  change size (Wins off k) = fib (2*k) - ((k+1)*2^(k-2))
  omega

private theorem min_down (r : Row) (x y : Nat) (le : x≤y)
    (h : legal true y r=true) : legal true x r=true := by
  cases r with
  | nil => rfl
  | cons a t =>
    rw [legal_step] at h ⊢
    exact ⟨Nat.le_trans le h.1,h.2⟩

private theorem insert_ok (r : Row) (d v : Nat) (h : legal true d r=true)
    (l : d≤v) : legal true d (insertAt v r)=true := by
  induction r generalizing d with
  | nil => exact (legal_step _ _ _ _).mpr ⟨l,rfl⟩
  | cons a t ih =>
    rw [legal_step] at h
    rw [insertAt]
    split
    · rename_i e
      exact (legal_step _ _ _ _).mpr ⟨h.1,ih a h.2 (Nat.le_of_lt e)⟩
    · exact (legal_step _ _ _ _).mpr ⟨l,(legal_step true v a t).mpr ⟨by omega,h.2⟩⟩

private theorem insert_info (r : Row) (v : Nat) (odd : v%2=1) :
    mass (insertAt v r)=v+mass r ∧ oddCount (insertAt v r)=1+oddCount r ∧
    stamp (insertAt v r)=v+stamp r ∧ evenHalf (insertAt v r)=evenHalf r := by
  induction r with
  | nil =>
    simp [insertAt,mass_step,oddCount,stamp,evenHalf,odd]
  | cons x t ih =>
    rw [insertAt]
    split
    · simp only [mass_step,oddCount,stamp,evenHalf,ih.1,ih.2.1,ih.2.2.1,ih.2.2.2]
      exact ⟨by omega,by omega,by omega,True.intro⟩
    · rw [mass_step,oddCount,stamp,evenHalf,ite_eq_left odd,ite_eq_left odd,odd]
      exact ⟨rfl,rfl,rfl,rfl⟩

private theorem remove_info (r : Row) (d : Nat) (h : legal true d r=true)
    (p : oddCount r=1) :
    d≤stamp r ∧ stamp r%2=1 ∧ legal true d (doubleAll (evenHalf r))=true ∧
    insertAt (stamp r) (doubleAll (evenHalf r))=r := by
  induction r generalizing d with
  | nil => contradiction
  | cons x t ih =>
    rw [legal_step] at h
    rw [oddCount] at p
    by_cases odd : x%2=1
    · obtain ⟨ev,key⟩ := all_even (r:=t) (by omega)
      rw [stamp,evenHalf,ite_eq_left odd,ite_eq_left odd,key,Nat.add_zero,ev]
      refine ⟨h.1,odd,min_down t d x h.1 h.2,?_⟩
      cases t with
      | nil => rfl
      | cons y u =>
        have z : x≤y := ((legal_step true x y u).mp h.2).1
        rw [insertAt,ite_eq_right (by omega)]
    · obtain ⟨l,q,v,e⟩ := ih x h.2 (by omega)
      have unit : 2*(x/2)=x := by omega
      rw [stamp,evenHalf,ite_eq_right odd,ite_eq_right odd,Nat.zero_add]
      have a : doubleAll (x/2::evenHalf t)=x::doubleAll (evenHalf t) := by
        change 2*(x/2)::doubleAll (evenHalf t)=_
        rw [unit]
      rw [a]
      have lt : x<stamp t := by omega
      exact ⟨by omega,q,(legal_step _ _ _ _).mpr ⟨h.1,v⟩,
        by rw [insertAt,ite_eq_left lt,e]⟩

theorem insert_law : InsertLaw := by
  intro k j r lt old
  change j<k at lt
  obtain ⟨m,q⟩ := (to_forms (d:=1) (n:=j) (r:=r) (o:=true) (by decide)).mp old
  have odd : (2*(k-j)+1)%2=1 := by omega
  have lower : 2≤2*(k-j)+1 := by omega
  obtain ⟨x,y,z,u⟩ := insert_info (doubleAll r) _ odd
  obtain ⟨a,b,c,d⟩ := double_info r
  refine ⟨⟨to_lone.mpr ?_,?_⟩,?_⟩
  · change (mass (insertAt (2*(k-j)+1) (doubleAll r))=2*k+1 ∧
        legal true 2 (insertAt (2*(k-j)+1) (doubleAll r))=true) ∧
        oddCount (insertAt (2*(k-j)+1) (doubleAll r))=1
    exact ⟨⟨by omega,insert_ok _ _ _ ((double_valid r true 1).mpr q) lower⟩,by omega⟩
  · change stamp (insertAt (2*(k-j)+1) (doubleAll r))=2*(k-j)+1
    omega
  · exact u.trans d

private theorem lone_back {k : Nat} {r : Row} (p : r∈Lone lit k) :
    2 ≤ stamp r ∧ stamp r%2=1 ∧ legal true 1 (evenHalf r)=true ∧
    insertAt (stamp r) (doubleAll (evenHalf r))=r ∧ 2*k+1=stamp r+2*mass (evenHalf r) := by
  obtain ⟨⟨a,b⟩,c⟩ := to_lone.mp p
  obtain ⟨l,q,v,e⟩ := remove_info r 2 b c
  have m := (insert_info (doubleAll (evenHalf r)) (stamp r) q).1
  rw [e,(double_info _).1] at m
  change mass r=2*k+1 at a
  exact ⟨l,q,(double_valid _ true 1).mp v,e,by omega⟩

theorem remove_law : RemoveLaw := by
  intro k j r l p
  obtain ⟨h,_,q,e,m⟩ := lone_back (k:=k) (r:=r) p.1
  have w : stamp r=2*(k-j)+1 := p.2
  change j<k at l
  rw [w] at e
  exact ⟨(to_forms (o:=true) (d:=1) (by decide)).mpr ⟨by omega,q⟩,e⟩

private theorem one_slice (k j : Nat) (l : j<k) : Counted (Hole k j) (Part j) := by
  have a : Counted (fun r => r∈Forms lit one j) (Part j) :=
    ⟨Forms lit one j,form_distinct _ _ _,rfl,fun _ => Iff.rfl⟩
  apply card_map (Make k j) a
  · exact fun r h => (insert_law _ _ _ l h).1
  · intro r s h v e
    have q : evenHalf (Make k j r)=r := (insert_law k j r l h).2
    have w : evenHalf (Make k j s)=s := (insert_law k j s l v).2
    exact q.symm.trans ((congrArg evenHalf e).trans w)
  · intro r p
    exact ⟨evenHalf r,(remove_law _ _ _ l p).1,(remove_law _ _ _ l p).2⟩

private theorem slice_count (k t : Nat) (l : t≤k) :
    Counted (fun r => ∃ j,j<t ∧ Hole k j r) (Suffix t) := by
  induction t with
  | zero =>
    refine ⟨[],List.nodup_nil,rfl,?_⟩
    intro r;simp
  | succ t ih =>
    have p := ih (by omega)
    have w := one_slice k t l
    change Counted _ (Suffix t+Part t)
    apply card_plus p w
    · rintro r ⟨j,e,h⟩ g
      have v : stamp r=2*(k-j)+1 := h.2
      have z : stamp r=2*(k-t)+1 := g.2
      omega
    · intro r
      constructor
      · rintro ⟨j,e,h⟩
        by_cases q : j=t
        · subst j;exact .inr h
        · exact .inl ⟨j,by omega,h⟩
      · rintro (⟨j,e,h⟩|h)
        · exact ⟨j,by omega,h⟩
        · exact ⟨t,by omega,h⟩

theorem odd_sum_law : OddSumLaw := by
  intro k
  apply card_unique _ (slice_count k k (Nat.le_refl _))
  refine ⟨Lone lit k,List.Nodup.sublist (List.filter_sublist ..) (form_distinct _ _ _),rfl,?_⟩
  intro r
  constructor
  · intro p
    obtain ⟨a,b,_,_,m⟩ := lone_back p
    refine ⟨mass (evenHalf r),by omega,p,?_⟩
    change stamp r=2*(k-mass (evenHalf r))+1
    omega
  · rintro ⟨_,_,h⟩
    exact h.1

theorem family_law : FamilyLaw := by
  intro k
  have a : Part (Room k)=Part (2*k)+Raw lit (Room k) := unit_law (2*k)
  have b : Raw lit (Room k)=Manuals k+Rejected lit k := split_law lit k
  have c : Rejected lit k=Suffix k := odd_sum_law k
  change Manuals k=Part (Room k)-Part (2*k)-Suffix k
  omega

theorem tag_law : TagLaw := by
  intro k b
  have e : Manuals k=Shapes k := family_law k
  rw [← e]
  exact RunNames.bits_law _ _

private theorem insert_preserves (r : Row) (x i : Nat) :
    mass (insertAt x r)=x+mass r ∧ oddCount (insertAt x r)=x%2+oddCount r ∧
    copies i (insertAt x r)=(if x=i then 1 else 0)+copies i r := by
  induction r with
  | nil => simp [mass_step,insertAt,oddCount,copies]
  | cons y t ih =>
    rw [insertAt]
    split
    · simp only [mass_step,oddCount,copies]
      omega
    · exact ⟨mass_step _ _,rfl,rfl⟩

private theorem sorting (r : Row) (h : legal false 2 r=true) :
    mass (sorted r)=mass r ∧ oddCount (sorted r)=oddCount r ∧
    legal true 2 (sorted r)=true ∧ Reorder r (sorted r) := by
  induction r with
  | nil => exact ⟨rfl,rfl,rfl,fun _ => rfl⟩
  | cons x t ih =>
    obtain ⟨l,p⟩ := (legal_step _ _ _ _).mp h
    obtain ⟨a,b,c,d⟩ := ih p
    rw [sorted]
    have v := insert_preserves (sorted t) x 0
    refine ⟨?_,?_,insert_ok _ _ _ c l,?_⟩
    · rw [v.1,mass_step,a]
    · rw [v.2.1,oddCount,b]
    · intro i
      unfold eqN
      rw [copies,(insert_preserves (sorted t) x i).2.2,show copies i t=copies i (sorted t) from d i]

private theorem missing_small (r : Row) (d i : Nat) (l : i<d) (h : legal true d r=true) :
    copies i r=0 := by
  induction r generalizing d with
  | nil => rfl
  | cons x t ih =>
    rw [legal_step] at h
    rw [copies,ite_eq_right (show x≠i by omega),ih x (by omega) h.2]

private theorem rigid (d : Nat) (r t : Row) (l : legal true d r=true)
    (h : legal true d t=true) (m : Reorder r t) : r=t := by
  induction r generalizing d t with
  | nil =>
    cases t with
    | nil => rfl
    | cons y z =>
      have q : copies y (y::z)=0 := Eq.symm (m y)
      simp [copies] at q
  | cons x v ih =>
    cases t with
    | nil =>
      have q : copies x (x::v)=0 := m x
      simp [copies] at q
    | cons y z =>
      rw [legal_step] at l h
      have eq : x=y := by
        by_cases p : x<y
        · have q : copies x (x::v)=copies x (y::z) := m x
          have w := missing_small z y x p h.2
          simp [copies,w,Nat.ne_of_gt p] at q
        by_cases g : y<x
        · have q : copies y (x::v)=copies y (y::z) := m y
          have w := missing_small v x y g l.2
          simp [copies,w,Nat.ne_of_gt g] at q
          omega
        omega
      subst y
      apply congrArg (List.cons x)
      apply ih x z l.2 h.2
      intro i
      have u : copies i (x::v)=copies i (x::z) := m i
      simp only [copies] at u
      exact Nat.add_left_cancel u

theorem canonical_law : CanonicalLaw := by
  intro k r h
  obtain ⟨⟨m,p⟩,u⟩ := (list_law _ _ _).mp h
  obtain ⟨a,b,c,d⟩ := sorting r p
  exact ⟨(list_law _ _ _).mpr ⟨⟨a.trans m,c⟩,by rw [b];exact u⟩,d⟩

theorem rigid_law : RigidLaw := by
  intro k r t h g m
  exact rigid 2 r t ((list_law _ _ _).mp h).1.2 ((list_law _ _ _).mp g).1.2 m

theorem quotient_law : QuotientLaw := by
  intro k r t h g
  obtain ⟨a,b⟩ := canonical_law _ _ h
  obtain ⟨c,d⟩ := canonical_law _ _ g
  constructor
  · intro eq i
    exact Eq.trans (b i) (Eq.trans (congrArg (copies i) eq) (Eq.symm (d i)))
  · intro m
    apply rigid_law _ _ _ a c
    intro i
    exact Eq.trans (Eq.symm (b i)) (Eq.trans (m i) (d i))

private theorem plain_of {r : Row} (h : legal true 2 r=true) :
    legal false 2 r=true := by
  induction r with
  | nil => rfl
  | cons x t ih =>
    rw [legal_step] at h ⊢
    exact ⟨h.1,ih (min_down t 2 x h.1 h.2)⟩

theorem return_law : ReturnLaw := by
  intro k r h
  obtain ⟨⟨m,p⟩,u⟩ := (list_law _ _ _).mp h
  have g : member (Wins off k) r := (list_law _ _ _).mpr ⟨⟨m,plain_of p⟩,u⟩
  obtain ⟨a,b⟩ := canonical_law _ _ g
  exact ⟨g,rigid_law _ _ _ a h (fun i => Eq.symm (b i))⟩

private theorem col_count (m d : Nat) (h : 0<d) :
    Counted (fun r => mass r=m ∧ legal true d r=true) (Column m d) :=
  ⟨Forms true d m,form_distinct _ _ _,rfl,fun _ => to_forms h⟩

theorem coin_law : CoinLaw := by
  intro m d hd le
  change 0<d at hd
  change d≤m at le
  let exactHead := fun r : Row => ∃ t,r=d::t ∧ mass t=m-d ∧ legal true d t=true
  have w : Counted exactHead (Column (m-d) d) := by
    apply card_map (List.cons d) (col_count (m-d) d hd)
    · exact fun t h => ⟨t,rfl,h⟩
    · exact fun _ _ _ _ e => (List.cons.inj e).2
    · rintro r ⟨t,rfl,h⟩;exact ⟨t,h,rfl⟩
  apply card_unique (col_count m d hd)
  apply card_plus (col_count m (d+1) (by omega)) w
  · rintro _ ⟨_,p⟩ ⟨t,rfl,_⟩
    rw [legal_step] at p;omega
  · intro r
    constructor
    · rintro ⟨e,h⟩
      obtain ⟨x,t,rfl⟩ := nonempty_row e (by omega)
      rw [legal_step] at h
      by_cases v : x=d
      · subst x;rw [mass_step] at e
        exact .inr ⟨t,rfl,by omega,h.2⟩
      · exact .inl ⟨e,(legal_step _ _ _ _).mpr ⟨by omega,h.2⟩⟩
    · rintro (⟨e,h⟩|⟨t,rfl,l,q⟩)
      · exact ⟨e,min_down r d (d+1) (by omega) h⟩
      · rw [mass_step,legal_step]
        exact ⟨by omega,Nat.le_refl _,q⟩

theorem table_law : TableLaw := by
  intro n m d _ l _
  unfold Cell both implies eqN leN ltN minus successor addN zero one
  refine ⟨?_,?_⟩
  · intro e;subst m
    rfl
  · intro pos
    refine ⟨?_,coin_law _ _ l⟩
    intro hi
    apply card_unique (col_count m d l)
    refine ⟨[],List.nodup_nil,rfl,?_⟩
    intro r
    constructor
    · simp
    · rintro ⟨e,h⟩
      obtain ⟨x,t,rfl⟩ := nonempty_row e pos
      rw [mass_step] at e
      rw [legal_step] at h
      omega

private theorem grid_equal (n : Nat) (g : Grid) (h : Table n g) (t m d : Nat)
    (low : m≤n) (pos : 0<d) (high : d≤n+1) (fuel : m+(n+1-d)<t) :
    g m d=Column m d := by
  induction t generalizing m d with
  | zero => omega
  | succ t ih =>
    have a := h m d low pos high
    have b := table_law n m d low pos high
    unfold Cell both implies ltN leN zero eqN addN minus successor at a b
    by_cases q : m=0
    · exact (a.1 q).trans (b.1 q).symm
    by_cases s : m<d
    · exact ((a.2 (by omega)).1 s).trans ((b.2 (by omega)).1 s).symm
    rw [(a.2 (by omega)).2 (by omega),(b.2 (by omega)).2 (by omega),
        ih m (d+1) low (by omega) (by omega) (by omega),
        ih (m-d) d (by omega) pos high (by omega)]

theorem cell_law : CellLaw := by
  intro n g m d h low pos high
  exact grid_equal n g h (m+(n+1-d)+1) m d low pos high (Nat.lt_succ_self _)

theorem read_law : ReadLaw := by
  intro k g h
  have top : Room k=2*k+1 := rfl
  have good (i) (hi : i≤Room k) : g i one=Part i :=
    cell_law _ _ _ _ h hi (show 0<1 by decide) (show 1≤Room k+1 by omega)
  have lower (t : Nat) (l : t≤k) : addUp (fun j => g j one) t=Suffix t := by
    induction t with
    | zero => rfl
    | succ i ih =>
      change addUp _ i+g i one=Suffix i+Part i
      rw [good i (by omega),ih (by omega)]
  have e : Manuals k=Shapes k := family_law k
  change Manuals k=g (Room k) one-g (2*k) one-addUp (fun j=>g j one) k
  rw [good (Room k) (Nat.le_refl _),good (2*k) (by omega),lower k (Nat.le_refl _)]
  exact e

end TwoPencils
