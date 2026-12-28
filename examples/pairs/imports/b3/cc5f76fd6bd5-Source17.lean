import TwoEndorsements

/- A path lists the records whose outgoing information it uses.
   The last name is separate. It need not be opened for a meeting. -/
namespace Source17

inductive Entry where
  | root
  | gap
  | via (first : Nat) (others : List Nat)
  deriving DecidableEq

abbrev Graph := Nat → Entry

def parents : Entry → List Nat
  | .root | .gap => []
  | .via x xs => x::xs

def known : Entry → Bool
  | .gap => false
  | _ => true

inductive Path (g : Graph) : Nat → Nat → List Nat → Prop where
  | here (x : Nat) : Path g x x []
  | hop {x y z l} : y∈parents (g x) → Path g y z l → Path g x z (x::l)

def reaches (g : Graph) (x z : Nat) := ∃ l, Path g x z l
def bounded (g : Graph) (x n : Nat) :=
  ∀ y l, Path g x y l → l.length<n ∧ known (g y)=true
def closed (g : Graph) (x : Nat) := ∃ n, bounded g x n
def meeting (g : Graph) (a b : Nat) := ∃ x, reaches g a x ∧ reaches g b x
def covers (g : Graph) (x : Nat) (vs : List Nat) :=
  ∀ y, reaches g x y → y∈vs

variable {g : Graph} {a b x y z n : Nat} {l r : List Nat}

theorem append (p : Path g x y l) (q : Path g y z r) : Path g x z (l++r) := by
  induction p with
  | here => exact q
  | hop e _ ih => exact .hop e (ih q)

theorem split (p : Path g x y l) (h : z∈l) :
    ∃ s t, l=s++t ∧ Path g x z s ∧ Path g z y t ∧ t≠[] := by
  induction p with
  | here => cases h
  | @hop a b c xs e q ih =>
    rcases List.mem_cons.mp h with same|mem
    · subst z
      exact ⟨[],_,rfl,.here _,.hop e q,by simp⟩
    · obtain ⟨s,t,h1,h2,h3,h4⟩ := ih mem
      exact ⟨a::s,t,by rw [h1];rfl,.hop e h2,h3,h4⟩

theorem footprint (p : Path g x y l) (h : z∈l) : reaches g x z := by
  obtain ⟨s,_,_,e,_⟩ := split p h
  exact ⟨s,e⟩

theorem simple (p : Path g x y l) : ∃ s, Path g x y s ∧ s.Nodup ∧ s⊆l := by
  induction p with
  | here a => exact ⟨[],.here a,by simp,by simp⟩
  | @hop a b c xs e _ ih =>
    obtain ⟨s,q,nd,sub⟩ := ih
    by_cases h : a∈s
    · obtain ⟨u,v,h1,_,back,_⟩ := split q h
      rw [h1] at nd sub
      exact ⟨v,back,(List.nodup_append.mp nd).2.1,
        fun _ m => List.mem_cons_of_mem _ (sub (List.mem_append_right _ m))⟩
    · exact ⟨a::s,.hop e q,List.nodup_cons.mpr ⟨h,nd⟩,List.cons_subset_cons _ sub⟩

theorem repeat_path (p : Path g x x l) (ne : l≠[]) (k : Nat) :
    ∃ s, Path g x x s ∧ k≤s.length := by
  induction k with
  | zero => exact ⟨[],.here x,Nat.zero_le _⟩
  | succ _ ih =>
    obtain ⟨s,q,m⟩ := ih
    exact ⟨_,append p q,by rw [List.length_append];cases l <;> simp_all <;> omega⟩

theorem no_loop (h : closed g x) (p : Path g x x l) : l=[] := by
  obtain ⟨k,c⟩ := h
  by_cases empty : l=[]
  · exact empty
  obtain ⟨s,q,m⟩ := repeat_path p empty k
  exact (Nat.not_le_of_lt (c _ _ q).1 m).elim

theorem descend (h : closed g x) (e : y∈parents (g x)) : closed g y := by
  obtain ⟨k,c⟩ := h
  refine ⟨k,fun z s p => ?_⟩
  obtain ⟨lo,good⟩ := c _ _ (.hop e p)
  rw [List.length_cons] at lo
  exact ⟨by omega,good⟩

theorem no_repeats (p : Path g x y l) (h : closed g x) : l.Nodup := by
  induction p with
  | here => simp
  | @hop a b c xs e q ih =>
    refine List.nodup_cons.mpr ⟨fun mem => ?_,ih (descend h e)⟩
    obtain ⟨s,_,_,u,_⟩ := split q mem
    exact List.cons_ne_nil _ _ (no_loop h (.hop e u))

theorem cap (vs : List Nat) (v : covers g x vs) (h : closed g x) :
    bounded g x (vs.length+1) := by
  intro y s p
  have short := (no_repeats p h).length_le_of_subset (show s⊆vs from fun _ t => v _ (footprint p t))
  obtain ⟨_,k⟩ := h
  exact ⟨Nat.lt_succ_of_le short,(k _ _ p).2⟩

end Source17
