import Binary

/- Two individually writable requests require incompatible decisions
   on the very first bit. The long request uses a repeat as travel. -/
namespace Nine
open Stride

def bit (J k : Nat) : Bool := decide (k=1 ∨ k=2*J+2 ∨ k=2*J+4)

def rail (J n : Nat) := List.ofFn fun i : Fin n => bit J i.val

theorem read {J n k} {b : Bool} (h : (rail J n)[k]? = some b) :
    bit J k = b := by
  obtain ⟨_,e⟩ := List.getElem?_eq_some_iff.mp h
  simpa [rail] using e

theorem write {J n k} {b : Bool} (h : k < n) (e : bit J k = b) :
    (rail J n)[k]? = some b := by simp [rail,h,e]

def near := [false,true]
def far := [false,false,true,false,true]

theorem options {J n} (step : 2 ≤ J) (room : 2*J+5 ≤ n) :
    reachable (rail J n) false J 0 near ∧ reachable (rail J n) false J 0 far := by
  constructor
  · exact ⟨0,stay (write (by omega) (by simp [bit] <;> omega)),
      1,⟨by omega,by omega,write (by omega) (by simp [bit]),by simp⟩,True.intro⟩
  · refine ⟨J,?_,2*J,?_,2*J+2,?_,2*J+3,?_,2*J+4,?_,True.intro⟩
    all_goals
      refine ⟨by omega,by omega,write (by omega) ?_,by simp⟩
      simp [bit] <;> omega

theorem early {J n x} (f : move (rail J n) false J 0 false x)
    (h : reachable (rail J n) false J x near.tail) : x=0 := by
  obtain ⟨k,w,_⟩ := h
  have e := read f.2.2.1
  have g := read w.2.2.1
  have l := w.1
  have u := w.2.1
  have z := f.2.1
  simp only [bit,decide_eq_true_eq,decide_eq_false_iff_not] at e g
  omega

theorem late {J n x} (h : reachable (rail J n) false J x far.tail) : 2 ≤ x := by
  obtain ⟨i,a,j,b,k,c,l,d,_⟩ := h
  have u := a.2.1
  have v := b.2.1
  have w := c.2.1
  have z := d.2.1
  have p := c.1
  have q := d.1
  have h₁ := read b.2.2.1
  have h₂ := read c.2.2.1
  have h₃ := read d.2.2.1
  simp only [bit,decide_eq_true_eq,decide_eq_false_iff_not] at h₁ h₂ h₃
  omega

theorem split {J n} (step : 2 ≤ J) (room : 2*J+5 ≤ n) :
    ¬ causal (rail J n) false J := by
  obtain ⟨p,q⟩ := options step room
  rintro ⟨r,good⟩
  have e := early (good near p).1 (sound (good near p).2)
  have l := late (sound (good far q).2)
  omega

/-- A sharp universal guarantee. A longer track can still work,
    but these two words force failure on some binary track. -/
theorem exact_region (J n : Nat) :
    (∀ L : List Bool, L.length=n → causal L false J) ↔ J ≤ 1 ∨ n ≤ 2*J+4 := by
  constructor
  · intro all
    by_cases small : J ≤ 1
    · exact Or.inl small
    right
    apply Nat.le_of_not_gt
    intro f
    exact split (n:=n) (J:=J) (by omega) (by omega) (all _ (by simp [rail]))
  · rintro (smallJ|len) L e
    · exact causal_of (small L smallJ)
    exact causal_of (Binary.online (by omega))

theorem nine : ¬ causal [false,true,false,false,false,false,true,false,true] false 2 :=
  split (n:=9) (J:=2) (by decide) (by decide)

theorem seventeen :
    ¬ causal (rail 6 17) false 6 ∧
    (∀ L : List Bool, L.length=16 → causal L false 6) ∧
    (∀ L : List Bool, L.length=17 → causal L false 7) ∧
    (∀ L : List Bool, causal L true 6) :=
  ⟨split (by decide) (by decide),(exact_region 6 16).mpr (by decide),
    (exact_region 7 17).mpr (by decide),fun L => Flip.binary L 6⟩

end Nine
