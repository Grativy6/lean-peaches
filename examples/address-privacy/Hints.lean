import Events

/- Exact side-information prices for the very same address sets.
   The extra signal may inspect the full message in both cases. -/
namespace Hints
open Blocks Arrival Meter

variable {k n : Nat}

def price (D : Device k n) (m : Nat) :=
  ∃ send : Fin k → List (Fin k) → Fin m, ∃ decode : Nat → Fin m → Nat,
    ∀ a h, List.length h=n → decode (D.out (a::h)) (send a h)=since a h

theorem full (D : Device k n) {m} (l : n+1≤m) : price D m := by
  refine ⟨fun a h => ⟨min n (since a h),by omega⟩,fun _ b => b.val,?_⟩
  intro a h e
  exact Nat.min_eq_right (Nat.le_trans (index a h) (Nat.le_of_eq e))

theorem event_price (hk : 2≤k) (B : Layout k n) (p : 0<n) (m : Nat) :
    price (Events.device B) m ↔ n+1≤m := by
  refine ⟨?_,full _⟩
  rintro ⟨send,decode,ok⟩
  let a := B.edge 0
  let f := fun t : Fin (n+1) => send a (witness hk a n t.val)
  have at_time : ∀ t : Fin (n+1), decode (B.site 0 a) (f t)=t.val := by
    intro t
    obtain ⟨l,h⟩ := test_pair hk a (show t.val ≤ n by omega)
    have v := ok a _ l
    rw [show (Events.device B).out (a :: witness hk a n t.val)=B.site 0 a from
      Events.hides hk B p _,h] at v
    exact v
  have inj : ∀ i j, (f i).val=(f j).val → i=j := by
    intro i j e
    exact Fin.ext ((at_time i).symm.trans
      ((congrArg (decode (B.site 0 a)) (Fin.ext e)).trans (at_time j)))
  have pos := (f ⟨0,by omega⟩).isLt
  have v := Capacity.span _ inj (base:=0) (high:=m-1)
    (fun _ => Nat.zero_le _) (fun i => by have := (f i).isLt;omega) (by omega)
  omega

theorem turn_price (hk : 2≤k) (B : Layout k n) (p : 0<n) (m : Nat) :
    price (Print.device B) m ↔ 2 ≤ m := by
  constructor
  · rintro ⟨send,decode,ok⟩
    let a := B.edge 0
    obtain ⟨l,e⟩ := test_pair hk a (Nat.zero_le n)
    obtain ⟨u,v⟩ := test_pair hk a (show 1≤n by omega)
    have x := ok a _ l
    have y := ok a _ u
    change decode (Print.emit B _) _ = _ at x y
    rw [value,e] at x
    rw [value,v,show B.site 1 a=B.site 0 a from B.contact 0 p] at y
    have ne : (send a (witness hk a n 0)).val ≠ (send a (witness hk a n 1)).val := by
      intro h
      rw [Fin.ext h,y] at x
      contradiction
    have a0 := (send a (witness hk a n 0)).isLt
    have a1 := (send a (witness hk a n 1)).isLt
    omega
  · intro h
    obtain ⟨f,g⟩ := Tick.one_bit hk B
    let send := fun (a : Fin k) x => (⟨(Tick.parity (since a x)).val,by
      have := (Tick.parity (since a x)).isLt;omega⟩ : Fin m)
    let decode := fun i (b : Fin m) => f i (⟨b.val%2,by omega⟩ : Fin 2)
    refine ⟨send,decode,?_⟩
    intro a x l
    change decode (Print.emit B (a::x)) _ = _
    have e : decode (B.site (since a x) a) (send a x) =
        f (B.site (since a x) a) (Tick.parity (since a x)) := by
      unfold decode
      apply congrArg (f (B.site (since a x) a))
      exact Fin.ext (Nat.mod_eq_of_lt (Tick.parity _).isLt)
    rw [value,e]
    exact g _ (Nat.le_trans (index a x) (Nat.le_of_eq l)) _

theorem seventeen (B : Layout 17 16) :
    (∀ a z, final (Events.device B) a z ↔ final (Print.device B) a z) ∧
    (∀ m, price (Print.device B) m ↔ 2≤m) ∧
    (∀ m, price (Events.device B) m ↔ 17≤m) :=
  ⟨Events.same_set (by decide) _,turn_price (by decide) _ (by decide),
    event_price (by decide) _ (by decide)⟩

end Hints
