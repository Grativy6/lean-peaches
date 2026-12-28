import ReflectLoss
noncomputable section
namespace Fold
open Stripes Stripes.Run Stripes.Density Stripes.Frequency Stripes.Reflection
open Window.Settling

/- At a fixed split T is the parent index, L and R are the child
   indices and G is the loss. No assumption of symmetry yet. -/
abbrev Word := ℕ → ℕ
def enters (T L : Word) (i : ℕ) := T i=2 ∧ L i=0
def localOK (T L R G : Word) := ∀ i, T i≤2 ∧ 1≤R i ∧
  G i+L i+R i=T i+1 ∧ (G i=0 ∨ 2≤G i)
def down (d : ℕ) (T L G : Word) := ∀ i, enters T L (i+2^d) →
  enters T L i ∧ G (i+2^d)=G i
def far (a d : ℕ) (T L G : Word) := ∀ i, enters T L i → ∀ b, ∃ j, b≤j ∧
  Paired a d i j ∧ enters T L j ∧ G i=G j
def reflects (a d : ℕ) (T L R G : Word) := ∀ i j, Paired a d i j →
  (enters T L i ↔ enters T L j) ∧ G i=G j ∧ (R i=3 ↔ R j=3)

variable {a d i j k n p : ℕ} {T L R G : Word}

theorem arbitrarily_large (a d i b : ℕ) : ∃ j, b≤j ∧ Paired a d i j := by
  have u := Nat.le_mul_of_pos_left (i+b) (Nat.two_pow_pos d)
  refine ⟨2^d*(i+b)+(a-1)-i,by omega,?_⟩
  unfold Paired Nat.ModEq
  rw [show i + (2^d*(i+b)+(a-1)-i) = (a-1)+2^d*(i+b) by omega,
    Nat.add_mul_mod_self_left]

theorem reduce_word (h : down d T L G) (m : enters T L j)
    (ge : k≤j) (eq : k%2^d=j%2^d) : enters T L k ∧ G j=G k := by
  obtain ⟨v,hv⟩ := (Nat.modEq_iff_dvd' ge (n:=2^d)).mp eq
  have step (t : ℕ) (s : enters T L (k+2^d*t)) : enters T L k ∧ G (k+2^d*t)=G k := by
    induction t with
    | zero => simpa using s
    | succ t ih =>
      rw [Nat.mul_succ,← add_assoc] at s ⊢
      obtain ⟨z,w⟩ := h _ s
      exact ⟨(ih z).1,w.trans (ih z).2⟩
  rw [show j=k+2^d*v by omega] at m ⊢
  exact step v m

theorem two_legs (h : localOK T L R G) :
    reflects a d T L R G ↔ down d T L G ∧ far a d T L G := by
  constructor
  · intro eq
    constructor
    · intro i hit
      obtain ⟨j,_,pair⟩ := arbitrarily_large a d i 0
      have moved : Paired a d (i+2^d) j := by
        unfold Paired Nat.ModEq at *
        rw [add_right_comm,Nat.add_mod_right]
        exact pair
      obtain ⟨u,v,_⟩ := eq _ _ moved
      obtain ⟨r,s,_⟩ := eq _ _ pair
      exact ⟨r.mpr (u.mp hit),v.trans s.symm⟩
    · intro i hi b
      obtain ⟨j,ge,pair⟩ := arbitrarily_large a d i b
      exact ⟨j,ge,pair,(eq _ _ pair).1.mp hi,(eq _ _ pair).2.1⟩
  · rintro ⟨low,hi⟩
    have carry (i j : ℕ) (pair : Paired a d i j) (q : enters T L i) :
        enters T L j ∧ G i=G j := by
      obtain ⟨x,lo,t,hx,e⟩ := hi i q j
      obtain ⟨z,y⟩ := reduce_word low hx lo (pair.partner t)
      exact ⟨z,e.trans y⟩
    intro i j pair
    have s : enters T L i ↔ enters T L j :=
      ⟨fun q => (carry _ _ pair q).1,fun q => (carry _ _ pair.flip q).1⟩
    have idle (x : ℕ) (empty : ¬enters T L x) : G x=0 := by
      have := h x
      unfold enters at empty
      omega
    have e : G i=G j := by
      by_cases q : enters T L i
      · exact (carry _ _ pair q).2
      · rw [idle i q,idle j (mt s.mpr q)]
    have right (x : ℕ) : R x=3 ↔ enters T L x ∧ G x=0 := by
      have := h x
      unfold enters
      omega
    exact ⟨s,e,by rw [right,right,s,e]⟩

def top (a d : ℕ) (k : ℕ) := symbol k a d
def left (a d : ℕ) (k : ℕ) := symbol k a (d+1)
def right (a d : ℕ) (k : ℕ) := symbol k (a+2^d) (d+1)
def lossAt (a d : ℕ) (k : ℕ) := loss (cleared k) a d
def realBoard (a d : ℕ) := reflects a d (top a d) (left a d) (right a d) (lossAt a d)
def realFacts (a d : ℕ) :=
  localOK (top a d) (left a d) (right a d) (lossAt a d) ∧
  down d (top a d) (left a d) (lossAt a d) ∧ far a d (top a d) (left a d) (lossAt a d)

theorem build (g : Shape a n p) (inside : a<2^d) : realFacts a d := by
  refine ⟨?_,?_,?_⟩
  · intro k
    have depth := g.depth_bound inside
    refine ⟨g.cap inside k,positive_right inside (by have := g.gap;have := g.length;omega) k,
      Stripes.Flow.balance k inside,?_⟩
    have pay := loss_zero_or_two_le (cleared k) a d
    dsimp only at pay
    unfold lossAt loss
    omega
  · intro k h
    have seed : Seed (k+2^d) a d := ⟨inside,h⟩
    obtain ⟨r,_,e⟩ := same_place (l:=k) g seed (Nat.add_mod_right _ _)
    exact ⟨r.2,e.symm⟩
  · intro i m b
    let u := Stripes.Reflection.precision a (Run.cost i a) d
    obtain ⟨j,h,pair⟩ := arbitrarily_large a u i (a+b)
    obtain ⟨r,_,e⟩ := near_loss g (show Seed i a d from ⟨inside,m⟩) (by omega : a≤j) pair
    exact ⟨j,by omega,pair.reduce (by unfold u Stripes.Reflection.precision;omega),r.2,e.symm⟩

theorem compare_source (g : Shape a n p) (inside : a<2^d) : realBoard a d := by
  intro i j pair
  obtain ⟨e,x,y⟩ := Stripes.Reflection.reflect g inside pair
  exact ⟨⟨fun h => (e.mp ⟨inside,h⟩).2,fun h => (e.mpr ⟨inside,h⟩).2⟩,x,y⟩

end Fold
