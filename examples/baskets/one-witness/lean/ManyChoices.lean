import Exchange
namespace ManyChoices
variable {X : Type}
def Many (n : Nat) (ok : List X → Prop) :=
  ∃ ws : List (List X), ws.Nodup ∧ ws.length = n ∧ ∀ w ∈ ws, ok w

def Replaceable (good : List X → Prop) (s : X → Prop) :=
  ∀ x xs, good (x::xs) → ∃ y, s y ∧ good (xs ++ [y])
def SymmetricRows (good : List X → Prop) := ∀ {l r}, List.Perm l r → good l → good r
def DistinctRows (good : List X → Prop) := ∀ {l}, good l → l.Nodup

theorem many_law {P Q : List X → Prop} {n : Nat} (h : Many n P)
    (g : ∀ w, P w → Q w) : Many n Q := by
  obtain ⟨ws,a,b,c⟩ := h
  exact ⟨ws,a,b,fun w e => g w (c w e)⟩

theorem branches_law {n : Nat} (choices : List X) (ok : List X → Prop)
    (unique : choices.Nodup) (grow : ∀ x ∈ choices, Many n (fun w => ok (x::w))) :
    Many (choices.length*n) (fun w => ok w ∧ ∃ x ∈ choices, ∃ tail, w=x::tail) := by
  induction choices with
  | nil => exact ⟨[],by simp,by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨fresh,un⟩ := List.nodup_cons.mp unique
    obtain ⟨left,d0,l0,p0⟩ := grow x (by simp)
    obtain ⟨right,d1,l1,p1⟩ := ih un (fun z hz => grow z (by simp [hz]))
    refine ⟨left.map (List.cons x) ++ right,?_,?_,?_⟩
    · apply List.Nodup.append (d0.map (by intro u v e; exact (List.cons.inj e).2)) d1
      intro w hi hj
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hi
      obtain ⟨y,mem,u,e⟩ := (p1 _ hj).2
      exact fresh ((List.cons.inj e).1.symm ▸ mem)
    · simp [l0,l1,Nat.succ_mul,Nat.add_comm]
    · intro w a
      rcases List.mem_append.mp a with i|i
      · obtain ⟨u,b,rfl⟩ := List.mem_map.mp i
        exact ⟨p0 u b,x,by simp,u,rfl⟩
      · obtain ⟨v,y,m,u,e⟩ := p1 _ i
        exact ⟨v,y,List.mem_cons_of_mem x m,u,e⟩

theorem fill_law {good : List X → Prop} {s : X → Prop} (switch : Replaceable good s)
    (spare locked : List X) (h : good (spare++locked)) :
    ∃ fresh : List X, fresh.length=spare.length ∧ (∀ x∈fresh, s x) ∧ good (locked++fresh) := by
  induction spare generalizing locked with
  | nil => exact ⟨[],rfl,by simp,by simpa using h⟩
  | cons a rest ih =>
    obtain ⟨z,mem,ok⟩ := switch a (rest++locked) h
    rw [List.append_assoc] at ok
    obtain ⟨f,len,live,all⟩ := ih (locked++[z]) ok
    refine ⟨z::f,by simp [len],List.forall_mem_cons.mpr ⟨mem,live⟩,?_⟩
    simpa using all

theorem factorial_law {good : List X → Prop} (permute : SymmetricRows good) (distinct : DistinctRows good)
    (slots : List (X → Prop)) (replace : ∀ s∈slots, Replaceable good s)
    (spare fixed : List X) (len : spare.length=slots.length) (h : good (spare++fixed)) :
    Many (Nat.factorial slots.length)
      (fun w => List.Forall₂ (fun f x => f x) slots w ∧ good (fixed++w)) := by
  induction slots generalizing spare fixed with
  | nil =>
    have a : spare=[] := List.length_eq_zero_iff.mp len
    exact ⟨[[]],by simp,by simp,by intro w m; simp at m;subst w; exact ⟨.nil,by simpa [a] using h⟩⟩
  | cons s tail ih =>
    obtain ⟨opts,card,live,ok⟩ := fill_law (replace s (by simp)) spare fixed h
    have nodup : opts.Nodup := (distinct ok).of_append_right
    rw [List.length_cons,Nat.factorial_succ,←List.length_cons (a:=s),←len,←card]
    refine many_law (branches_law opts _ nodup ?_) (fun _ proof => proof.1)
    intro z hz
    have sz := live z hz
    obtain ⟨a,b,eq⟩ := List.mem_iff_append.mp hz
    rw [eq] at card ok
    have plen : (a++b).length=tail.length := by simp at card len ⊢;omega
    have k : good ((a++b)++(fixed++[z])) := by
      have h0 : good (fixed ++ z::(a++b)) := permute (List.Perm.append_left _ List.perm_middle) ok
      apply permute List.perm_append_comm
      simpa using h0
    obtain ⟨w,d,n,g⟩ := ih (fun u m => replace u (List.mem_cons_of_mem _ m)) (a++b) (fixed++[z]) plen k
    refine ⟨w,d,n,?_⟩
    intro row mem
    obtain ⟨p,q⟩ := g row mem
    exact ⟨.cons sz p,by simpa using q⟩
end ManyChoices
