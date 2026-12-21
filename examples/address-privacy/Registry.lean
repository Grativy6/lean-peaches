import Numbering

/- An index names a minimal privacy agreement. Larger allowances
   may be served by any compatible minimal agreement. -/
namespace Registry
open Capacity Frontier Meter Numbering

variable {k n : Nat}

def size (k n : Nat) := Bins.ways ((n+1)/2) k n

def code (n : Nat) (c : Fin k → Nat) :=
  rank ((n+1)/2) k n (demand n c)

theorem admissible (hk : 2≤k) {c : Fin k → Nat} (h : minimal n c) :
    allowed ((n+1)/2) n (demand n c) := by
  obtain ⟨ok,_,t⟩ := (minimal_iff hk n c).mp h
  refine ⟨t,?_⟩
  intro i
  have := ok.2 i
  omega

theorem bounds (hk : 2≤k) {c : Fin k → Nat} (h : minimal n c) :
    code n c < size k n := inside (admissible hk h)

theorem injective (hk : 2≤k) {c d : Fin k → Nat} (p : minimal n c) (q : minimal n d)
    (e : code n c = code n d) : c=d := by
  have v := unique (admissible hk p) (admissible hk q) e
  funext a
  have l := ((minimal_iff hk n c).mp p).2.1 a
  have u := ((minimal_iff hk n d).mp q).2.1 a
  have t := congrFun v a
  unfold demand at t
  omega

theorem surjective (k n : Nat) (z : Fin (size k n)) :
    ∃ c : Fin k → Nat, minimal n c ∧ code n c=z.val := by
  obtain ⟨v,⟨len,small⟩,eq⟩ :=
    onto (cap:=(n+1)/2) (k:=k) (t:=n) z.isLt
  let f := fun i => n+1-v i
  have t : demand n f=v := by
    funext i
    have := small i
    change n+1-(n+1-v i)=v i
    omega
  have h : feasible n f := by
    rw [feasible,t,len]
    refine ⟨Nat.le_refl _,?_⟩
    intro i
    have := small i
    omega
  refine ⟨f,used n h (fun i => Nat.sub_le _ _) (by rw [t,len]),?_⟩
  rwa [code,t]

/-- Even a completely different physical layout cannot simultaneously
    serve two distinct minimal agreements with a single fixed device. -/
theorem conflict {c d : Fin k → Nat} (hk : 2≤k) (p : minimal n c) (q : minimal n d)
    {D : Device k n} (x : fits D c) (y : fits D d) : c=d := by
  let f := fun i => min (c i) (d i)
  have v : fits D f := by
    intro i
    by_cases e : c i ≤ d i
    · rw [show f i=c i by exact Nat.min_eq_left e]
      exact x i
    rw [show f i=d i by exact Nat.min_eq_right (by omega)]
    exact y i
  have g := necessity hk v
  exact (p.2 _ g (fun _ => Nat.min_le_left _ _)).symm.trans
    (q.2 _ g (fun _ => Nat.min_le_right _ _))

/-- Each program chooses one device before any request. It may use a
    different placement for every program but has no extra policy input. -/
def menu (k n m : Nat) :=
  ∃ bank : Fin m → Device k n,
    ∀ c, feasible n c → ∃ i, fits (bank i) c

theorem required (hk : 2≤k) {m} (h : menu k n m) : size k n ≤ m := by
  obtain ⟨bank,h⟩ := h
  have service : ∀ z : Fin (size k n), ∃ i : Fin m,
      ∃ c : Fin k → Nat, minimal n c ∧ code n c=z.val ∧ fits (bank i) c := by
    intro z
    obtain ⟨c,p,e⟩ := surjective k n z
    obtain ⟨i,u⟩ := h c p.1
    exact ⟨i,c,p,e,u⟩
  let pick := fun z => Classical.choose (service z)
  have inj : ∀ x y, (pick x).val=(pick y).val → x=y := by
    intro x y eq
    have found : ∀ z, ∃c : Fin k → Nat,
        minimal n c ∧ code n c=z.val ∧ fits (bank (pick z)) c :=
      fun z => Classical.choose_spec (service z)
    obtain ⟨a,p,e,r⟩ := found x
    obtain ⟨b,q,v,u⟩ := found y
    rw [Fin.ext eq] at r
    have g := conflict hk p q r u
    exact Fin.ext (e.symm.trans ((congrArg (code n) g).trans v))
  by_cases pos : 0<size k n
  · have i : Fin (size k n) := ⟨0,pos⟩
    have z := (pick i).isLt
    have l := span (fun x => (pick x).val) inj (base:=0) (high:=m-1)
      (fun _ => Nat.zero_le _) (fun x => by have := (pick x).isLt;omega) pos
    omega
  omega

theorem enough (hk : 2≤k) (n m : Nat) (bound : size k n ≤ m) : menu k n m := by
  have serve : ∀ i : Fin m, ∃ D : Device k n,
      ∀ c, minimal n c → code n c=i.val → fits D c := by
    intro i
    by_cases valid : i.val < size k n
    · obtain ⟨c,h,e⟩ := surjective k n ⟨_,valid⟩
      obtain ⟨D,q,_⟩ := sufficiency hk h.1
      refine ⟨D,?_⟩
      intro d g x
      have eq := injective hk g h (x.trans e.symm)
      rwa [eq]
    · have p := (Exposure.uniform hk n (Exposure.worst k n)).mpr (Nat.le_refl _)
      obtain ⟨D,_,_⟩ := sufficiency hk p
      exact ⟨D,fun _ g x => (valid (x ▸ bounds hk g)).elim⟩
  refine ⟨fun i => Classical.choose (serve i),?_⟩
  intro c h
  obtain ⟨s,ok,small⟩ := tighten hk h
  have p := realized ok
  let i : Fin m := ⟨code n (profile s n),Nat.lt_of_lt_of_le (bounds hk p) bound⟩
  have fitsSmall := Classical.choose_spec (serve i) _ p rfl
  refine ⟨i,?_⟩
  intro a
  obtain ⟨v,j,y⟩ := fitsSmall a
  exact ⟨v,Nat.le_trans j (small a),y⟩

theorem menu_iff (hk : 2≤k) (n m : Nat) : menu k n m ↔ size k n ≤ m :=
  ⟨required hk,enough hk n m⟩

end Registry
