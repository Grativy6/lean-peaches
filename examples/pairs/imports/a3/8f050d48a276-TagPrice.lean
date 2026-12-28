import ReaderFamily
namespace Window.Readers
open OneEdge
variable {W O D : Type} (T : Task W O D)

/-- Enumerate only components containing an edge. Empty slots never count. -/
def Seats (n : ℕ) (slot : W → ℕ) (rep : ℕ → W) :=
  (∀ x,active T x → slot x < n) ∧
  (∀ i,i < n → active T (rep i) ∧ slot (rep i) = i) ∧
  (∀ x y,T.conflict.Adj x y → slot x = slot y) ∧
  ∀ x,active T x → T.conflict.Reachable (rep (slot x)) x

def advance (m : ℕ) :=
  ∃ k : (W → Bool) → ℕ,(∀ b,T.Sufficient b → k b < m) ∧ routed T T.Sufficient k

def after (quiet : Bool) (m : ℕ) :=
  ∃ (k : (W → Bool) → W → ℕ) (d : ℕ → Decoder O D),
    ∀ b,T.Sufficient b → (quiet = true → ∀ x y,T.conflict.Reachable x y → k b x = k b y) ∧
      ∀ x,k b x < m ∧
      ∀ o,d (k b x) o (T.see x o) (b x) ↔ T.want x o

def changes (r : W → Bool) (b : W → Bool) :=
  ∀ x y,T.conflict.Reachable x y → (r x ^^ b x) = (r y ^^ b y)

theorem mask_iff {r : W → Bool} (hr : T.Sufficient r) (b : W → Bool) :
    T.Sufficient b ↔ changes T r b := by
  have a := (T.sufficient_iff_proper _).mp hr
  rw [T.sufficient_iff_proper]
  constructor
  · rintro h x y ⟨p⟩
    exact T.walk_xor a h p
  · intro u x y e eq
    have h := u x y e.reachable
    rw [eq] at h
    exact a e (Bool.xor_left_inj.mp h)

/-- A private clue at the sender. Each whole component has one group number.
The widest group has n active components. A slot may be reused in other groups. -/
def blocks (n : ℕ) (group slot : W → ℕ) (rep : ℕ → ℕ → W) (big : ℕ) :=
  (∀ x,active T x → slot x < n) ∧
  (∀ i,i < n → active T (rep big i) ∧ group (rep big i) = big ∧ slot (rep big i) = i) ∧
  (∀ x y,T.conflict.Adj x y → group x = group y ∧ slot x = slot y) ∧
  ∀ x,active T x → T.conflict.Reachable (rep (group x) (slot x)) x

def keyed (group : W → ℕ) (m : ℕ) :=
  ∃ (k : (W → Bool) → ℕ → ℕ) (d : ℕ → Decoder O D),
    (∀ b,T.Sufficient b → ∀ i,k b i < m) ∧
    ∀ b,T.Sufficient b → ∀ x o,d (k b (group x)) o (T.see x o) (b x) ↔ T.want x o

theorem grouped_iff {n m big : ℕ} {group slot : W → ℕ} {rep : ℕ → ℕ → W} {r : W → Bool}
    (hr : T.Sufficient r) (H : blocks T n group slot rep big) : keyed T group m ↔ 2^n ≤ m := by
  classical
  obtain ⟨ran,seat,step,path⟩ := H
  have size : Fintype.card (Fin n → Bool) = 2^n := by simp
  constructor
  · rintro ⟨k,d,lim,u⟩
    have agree (b c : W → Bool) (hb : T.Sufficient b) (hc : T.Sufficient c) (x : W)
        (ac : active T x) (same : k b (group x) = k c (group x)) : b x = c x := by
      obtain ⟨y,e⟩ := ac
      have ne := (T.sufficient_iff_proper _).mp hc e
      have ne' : b x ≠ c y := by
        have xy := (step x y e).1
        obtain ⟨o,t,no⟩ := e
        intro eq
        apply no
        rw [←u b hb x o,←u c hc y o,same,xy,t,eq]
      revert ne ne'
      cases b x <;> cases c x <;> cases c y <;> decide
    let flip := fun (v : Fin n → Bool) (x : W) =>
      r x ^^ (if h : slot x < n then v ⟨slot x,h⟩ else false)
    have ok (v : Fin n → Bool) : T.Sufficient (flip v) := by
      apply (T.sufficient_iff_proper _).mpr
      intro x y e
      have ne := (T.sufficient_iff_proper _).mp hr e
      unfold flip
      simp only [(step x y e).2]
      exact fun h => ne (Bool.xor_left_inj.mp h)
    let f : (Fin n → Bool) → Fin m := fun v => ⟨k (flip v) big,lim _ (ok v) big⟩
    have inj : Function.Injective f := by
      intro v w eq
      have same : k (flip v) big = k (flip w) big := congrArg Fin.val eq
      funext i
      obtain ⟨present,toGroup,toSlot⟩ := seat i i.isLt
      have ev := agree _ _ (ok v) (ok w) _ present (by rw [toGroup,same])
      simpa [flip,toSlot,i.isLt] using ev
    simpa only [size,Fintype.card_fin] using Fintype.card_le_of_injective f inj
  · intro budget
    let e := Fintype.equivFinOfCardEq size
    let word := fun (b : W → Bool) (a : ℕ) (i : Fin n) => b (rep a i)
    let k := fun b a => (e (word b a)).val
    let d : ℕ → Decoder O D := fun j o v msg =>
      ∃ c y,T.Sufficient c ∧ k c (group y)=j ∧ T.see y o=v ∧ c y=msg ∧ T.want y o
    refine ⟨k,d,fun b _ a => (e (word b a)).isLt.trans_le budget,?_⟩
    intro b hb x o
    constructor
    · rintro ⟨c,y,hc,eq,t,ev,yes⟩
      by_contra no
      have edge : T.conflict.Adj y x := ⟨o,t,fun h => no (h.mp yes)⟩
      have ac : active T x := ⟨y,edge.symm⟩
      rw [(step y x edge).1] at eq
      have same : c (rep (group x) (slot x)) = b (rep (group x) (slot x)) :=
        congrFun (e.injective (Fin.ext eq)) (⟨slot x,ran x ac⟩ : Fin n)
      have h := (mask_iff T hr c).mp hc _ _ (path x ac)
      rw [same,(mask_iff T hr b).mp hb _ _ (path x ac)] at h
      exact (T.sufficient_iff_proper _).mp hc edge (ev.trans (Bool.xor_right_inj.mp h))
    · exact fun h => ⟨b,x,hb,rfl,rfl,rfl,h⟩

theorem advance_iff {n m : ℕ} {slot : W → ℕ} {rep : ℕ → W} {r : W → Bool}
    (hr : T.Sufficient r) (H : Seats T n slot rep) : advance T m ↔ 2^n ≤ m := by
  have hs : blocks T n (fun _ => 0) slot (fun _ => rep) 0 :=
    ⟨H.1,fun i hi => ⟨(H.2.1 i hi).1,rfl,(H.2.1 i hi).2⟩,
     fun x y e => ⟨rfl,H.2.2.1 x y e⟩,H.2.2.2⟩
  rw [←grouped_iff T hr hs]
  constructor
  · rintro ⟨k,lim,d,h⟩
    exact ⟨fun b _ => k b,d,fun b hb _ => lim b hb,h⟩
  · rintro ⟨k,d,lim,h⟩
    exact ⟨fun b => k b 0,fun b hb => lim b hb 0,d,h⟩

theorem after_iff {m : ℕ} {r : W → Bool} (hr : T.Sufficient r) {x : W}
    (cx : active T x) (quiet : Bool) : after T quiet m ↔ 2 ≤ m := by
  obtain ⟨y,edge⟩ := cx
  have comp : T.Sufficient (fun z => !(r z)) := by
    apply (T.sufficient_iff_proper _).mpr
    intro u v e
    simpa using (T.sufficient_iff_proper _).mp hr e
  constructor
  · rintro ⟨k,d,h⟩
    have a := (h _ hr).2 x
    have b := (h _ comp).2 y
    have diff := (T.sufficient_iff_proper _).mp hr edge
    have same : r x = !(r y) := by revert diff; cases r x <;> cases r y <;> decide
    obtain ⟨o,t,no⟩ := edge
    have ne : k r x ≠ k (fun z => !(r z)) y := by
      intro eq
      apply no
      rw [←a.2 o,←b.2 o,eq,t,same]
    have := a.1
    have := b.1
    omega
  · intro h
    obtain ⟨d,ok⟩ := id hr
    refine ⟨fun b x => if r x ^^ b x then 1 else 0,fun i o v m => d o v (decide (i=1) ^^ m),?_⟩
    intro b hb
    constructor
    · intro _ x y u
      dsimp only
      rw [(mask_iff T hr b).mp hb x y u]
    intro z
    constructor
    · dsimp only
      split <;> omega
    · intro o
      convert ok z o using 2
      have clear (a b : Bool) : (decide (a = b) != b) = !a := by cases a <;> cases b <;> decide
      simp [clear]
end Window.Readers
