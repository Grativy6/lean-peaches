import ThreeBudgets
noncomputable section
namespace BadValue
open ClockAlgebra ClockRank Crossings ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents TileChoice AllFour Survival FourByThree OneFaded SpareWall ReservePrice ThreeBudgets
set_option maxHeartbeats 7000000
set_option maxRecDepth 8500

variable {T V : Type}

def ReadAt (p : T → V → Prop) : List T → List V → Nat → Prop
 | [],[],_ => True
 | t::ts,w::ws,b => (p t w ∧ ReadAt p ts ws b) ∨ (0<b ∧ ReadAt p ts ws (b-1))
 | _,_,_ => False

def Intersects (p q : T → V → Prop) (t : T) := ∃ w, p t w ∧ q t w
def SharedWord (p q : T → V → Prop) (ts : List T) (a b : Nat) :=
  ∃ ws, ReadAt p ts ws a ∧ ReadAt q ts ws b
def Common (p q : T → V → Prop) (ts : List T) (a b : Nat) :=
  ∃ us : List T, us.Sublist ts ∧ ts.length≤us.length+a+b ∧ ∀ t∈us, Intersects p q t

private theorem omitOne {p q : T → V → Prop} {t : T} {ts : List T} {a b i j : Nat}
    (g : i+j<a+b) (h : Common p q ts i j) : Common p q (t::ts) a b := by
  obtain ⟨u,k,l,w⟩ := h
  exact ⟨u,k.cons t,by simp only [List.length_cons];omega,w⟩

theorem intersection_law {p q : T → V → Prop} (ts : List T) (a b : Nat)
    (g : SharedWord p q ts a b) : Common p q ts a b := by
  induction ts generalizing a b with
  | nil => exact ⟨[],.slnil,by simp,by simp⟩
  | cons t ts ih =>
    obtain ⟨ws,f,s⟩ := g
    cases ws with
    | nil => exact False.elim f
    | cons v vs =>
      rcases f with ⟨u,f⟩|⟨u,f⟩ <;> rcases s with ⟨w,s⟩|⟨w,s⟩
      · obtain ⟨us,sub,len,ok⟩ := ih a b ⟨vs,f,s⟩
        exact ⟨t::us,sub.cons_cons t,by simp only [List.length_cons];omega,
          List.forall_mem_cons.mpr ⟨⟨v,u,w⟩,ok⟩⟩
      · exact omitOne (i:=a) (j:=b-1) (by omega) (ih _ _ ⟨vs,f,s⟩)
      · exact omitOne (i:=a-1) (j:=b) (by omega) (ih _ _ ⟨vs,f,s⟩)
      · exact omitOne (i:=a-1) (j:=b-1) (by omega) (ih _ _ ⟨vs,f,s⟩)

theorem recover_law {p q : T → V → Prop} (hp : ∀ t, ∃ z, p t z) (hq : ∀ t, ∃ z, q t z)
    (ts : List T) (a b : Nat) (g : Common p q ts a b) : SharedWord p q ts a b := by
  obtain ⟨us,h,len,ok⟩ := g
  induction h generalizing a b with
  | slnil => exact ⟨[],trivial,trivial⟩
  | @cons u v t h ih =>
    simp only [List.length_cons] at len
    by_cases z : 0<a
    · obtain ⟨s,f,w⟩ := ih (a-1) b (by omega) ok
      obtain ⟨x,m⟩ := hq t
      exact ⟨x::s,.inr ⟨z,f⟩,.inl ⟨m,w⟩⟩
    · have lb := h.length_le
      obtain ⟨s,f,w⟩ := ih a (b-1) (by omega) ok
      obtain ⟨x,m⟩ := hp t
      exact ⟨x::s,.inl ⟨m,f⟩,.inr ⟨by omega,w⟩⟩
  | cons_cons t h ih =>
    simp only [List.length_cons] at len
    obtain ⟨⟨x,m,r⟩,tail⟩ := List.forall_mem_cons.mp ok
    obtain ⟨s,f,w⟩ := ih a b (by omega) tail
    exact ⟨x::s,.inl ⟨m,f⟩,.inl ⟨r,w⟩⟩

theorem common_iff (p q : T → V → Prop) (hp : ∀ t, ∃ z,p t z) (hq : ∀ t, ∃ z,q t z)
    (ts : List T) (a b : Nat) :
    SharedWord p q ts a b ↔ Common p q ts a b :=
  ⟨intersection_law ts a b,recover_law hp hq ts a b⟩
end BadValue
