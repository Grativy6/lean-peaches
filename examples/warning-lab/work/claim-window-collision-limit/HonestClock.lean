import Countdown
import Flexible

/-!
The Same Draw × Can You Break It?
The observer sees only the answers to draws. The band is the set of
thresholds still compatible with the earlier replies, endpoints included.
-/
namespace HonestClock
open BreakIt.Rank TheSameDraw DrawBatches

abbrev Band := Nat × Nat
def live (s : Band) (x : Nat) := s.1≤x ∧ x≤s.2
def width (s : Band) := s.2-s.1
def update (s : Band) (d : Nat) (answer : Bool) : Band :=
  if answer then (max s.1 (d+1),s.2) else (s.1,min s.2 d)

theorem exactly (s : Band) (p d q : Nat) :
    live (update s d (pick p d)) q ↔ live s q ∧ pick q d=pick p d := by
  by_cases h : d<p
  · simp [live,update,pick,h];omega
  · simp [live,update,pick,h];omega

def Attempt (N p : Nat) (s t : Band) :=
  live s p ∧ s.2≤N ∧ ∃ d<N, t=update s d (pick p d)
def Gain (N p : Nat) (s t : Band) := Attempt N p s t ∧ s≠t

theorem shrinks {N p : Nat} {s t : Band} (h : Attempt N p s t) :
    live t p ∧ t.2≤N ∧ s.1≤t.1 ∧ t.2≤s.2 := by
  obtain ⟨l,hi,d,_,rfl⟩ := h
  refine ⟨(exactly ..).mpr ⟨l,rfl⟩,?_⟩
  cases pick p d <;> simp [update] <;> omega

theorem drops (N p : Nat) : Falls (Gain N p) width := by
  intro s t h
  obtain ⟨l,_,x,y⟩ := shrinks h.1
  have diff : ¬(s.1=t.1 ∧ s.2=t.2) := fun e => h.2 (Prod.ext e.1 e.2)
  unfold live at l
  unfold width
  omega

theorem witness {N p : Nat} (k : Nat) {s : Band} (l : live s p) (v : s.2≤N)
    (w : width s=k) : Walk (Gain N p) s k := by
  induction k generalizing s with
  | zero => exact True.intro
  | succ k ih =>
    obtain ⟨lo,hi⟩ := l
    unfold width at w
    by_cases room : s.1 < p
    · let t : Band := (s.1+1,s.2)
      have question : t=update s s.1 (pick p s.1) := by
        simp [t,update,pick,room]
      refine ⟨t,⟨⟨⟨lo,hi⟩,v,s.1,by omega,question⟩,?_⟩,?_⟩
      · intro eq
        have empty : s.1=s.1+1 := congrArg Prod.fst eq
        omega
      · exact ih (by unfold live t;simp only;omega) v (by unfold width t;simp only;omega)
    · let t : Band := (s.1,s.2-1)
      have question : t=update s (s.2-1) (pick p (s.2-1)) := by
        have e : ¬s.2-1 < p := by omega
        simp [t,update,pick,e]
      refine ⟨t,⟨⟨⟨lo,hi⟩,v,s.2-1,by omega,question⟩,?_⟩,?_⟩
      · intro eq
        have empty : s.2=s.2-1 := congrArg Prod.snd eq
        omega
      · exact ih (by unfold live t;simp only;omega) (by unfold t;simp only;omega)
          (by unfold width t;simp only;omega)

theorem longest_here {N p : Nat} {s : Band} (l : live s p) (v : s.2≤N) :
    longest (Gain N p) (width s) s = width s := by
  have upper : ∀ n, Walk (Gain N p) s n → n≤width s :=
    fun _ w => length_le (drops N p) w
  exact Nat.le_antisymm (longest_le upper (drops N p))
    ((longest_spec upper).2 _ (witness _ l v rfl))

theorem honest_budget {N p B : Nat} {s : Band} (l : live s p) (v : s.2≤N) :
    (∃ f : Band → Nat, FallsFrom (Gain N p) s f ∧ f s≤B) ↔ width s≤B := by
  rw [←local_budget_iff]
  exact ⟨fun h => h _ (witness _ l v rfl),
    fun h _ w => Nat.le_trans (length_le (drops N p) w) h⟩

theorem smaller_countdown {N p : Nat} {s t : Band} {f : Band → Nat}
    (start : live s p) (bound : s.2≤N)
    (r : Reaches (Gain N p) s t) (ok : FallsFrom (Gain N p) s f) : width t≤f t := by
  have bounds : live t p ∧ t.2≤N := by
    induction r with
    | here => exact ⟨start,bound⟩
    | more _ h _ => exact ⟨(shrinks h.1).1,(shrinks h.1).2.1⟩
  exact length_le_from ok r (witness _ bounds.1 bounds.2 rfl)

theorem replay (s : Band) (p d : Nat) :
    update (update s d (pick p d)) d (pick p d)=update s d (pick p d) := by
  cases pick p d <;> simp [update]

theorem any_length {N p d : Nat} (h : p≤N) (test : d<N) (k : Nat) :
    Walk (Attempt N p) (0,N) (k+1) := by
  let s := update (0,N) d (pick p d)
  have first : Attempt N p (0,N) s := ⟨⟨Nat.zero_le _,h⟩,Nat.le_refl _,d,test,rfl⟩
  have same : Attempt N p s s :=
    ⟨(shrinks first).1,(shrinks first).2.1,d,test,(replay _ _ _).symm⟩
  have more : ∀ j, Walk (Attempt N p) s j := by
    intro j
    induction j with
    | zero => exact True.intro
    | succ _ ih => exact ⟨s,same,ih⟩
  exact ⟨s,first,more k⟩

theorem no_clock {N p : Nat} (h : p≤N) (nonempty : 0<N) :
    ¬∃ f : Band → Nat, FallsFrom (Attempt N p) (0,N) f := by
  rintro ⟨f,r⟩
  exact Nat.not_succ_le_self _ (length_le_from r .here (any_length h nonempty (f (0,N))))

theorem side_by_side :
    (Checks 100 60 (fun d => d=59 ∨ d=60)) ∧
    least 100 7 7 ∧
    longest (Gain 100 60) 100 (0,100)=100 ∧
    ¬∃ f : Band → Nat, FallsFrom (Attempt 100 60) (0,100) f := by
  exact ⟨(sixty _).mpr (by decide),hundred.2.2.2.2.2.2,
    longest_here (s:=(0,100)) (by unfold live;decide) (by decide),no_clock (by decide) (by decide)⟩

end HonestClock
