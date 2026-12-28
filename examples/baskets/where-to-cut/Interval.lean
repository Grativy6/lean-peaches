import RunNames
namespace Parcel
open RunNames

def plusC (a b : Nat) := a+b
def width {T : Type} (xs : List T) := xs.length
def allLists (T : Type) (p : List T → Prop) := ∀ xs, p xs
def someList (T : Type) (p : List T → Prop) := ∃ xs, p xs

-- A neutral symbol can be ignored. Duplicate evidence adds no new support.
def Keeps {T : Type} (P : List T → Prop) (z : T) :=
  ∀ xs ys, (∀ x ∈ xs, x = z ∨ x ∈ ys) → P xs → P ys
def Price {T : Type} (P : List T → Prop) (a : Nat) :=
  1 ≤ a ∧ (∀ xs, P xs → a ≤ xs.length) ∧
  (∃ z, Keeps P z) ∧ ∃ xs, xs.length = a ∧ P xs
def allProblems
    (goal : (T : Type) → (List T → Prop) → (List T → Prop) → Nat → Nat → Prop) :=
  ∀ T P Q a b, Price P a → Price Q b → goal T P Q a b
def success {T : Type} (P Q : List T → Prop) (xs : List T) (k : Nat) :=
  P (xs.take k) ∧ Q (xs.drop k)

def Band : Nat → Nat → Nat → Nat → Prop :=
fun m a b i => both (leN a i) (leN (plusC i b) m)

def Inside : Nat → Nat → Nat → Prop :=
fun lo hi k => both (leN lo k) (leN k hi)

def SpaceLaw : Prop :=
allProblems (fun T P Q a b => allLists T (fun xs => allN (fun k =>
  implies (success P Q xs k) (Band (width xs) a b k))))

def BetweenLaw : Prop :=
allProblems (fun T P Q _ _ => allLists T (fun xs =>
  allN (fun lo => allN (fun hi => allN (fun i =>
    implies (success P Q xs lo) (implies (success P Q xs hi)
      (implies (Inside lo hi i) (success P Q xs i))))))))

def BlankLaw : Prop :=
allProblems (fun T P Q _ _ => allN (fun m =>
  someList T (fun xs => both (eqN (width xs) m)
    (allN (fun k => deny (success P Q xs k))))))

def IntervalLaw : Prop :=
allProblems (fun T P Q a b => allN (fun m =>
  allN (fun lo => allN (fun hi => implies (leN lo hi)
    (iffP (both (leN a lo) (leN (plusC hi b) m))
      (someList T (fun xs => both (eqN (width xs) m)
        (allN (fun k => iffP (success P Q xs k) (Inside lo hi k))))))))))

variable {T : Type} {P Q : List T → Prop} {a b k : Nat}

theorem space_law : SpaceLaw := by
  intro S A B lo hi p q xs i h
  have x := p.2.1 _ h.1
  have y := q.2.1 _ h.2
  have pos := q.1
  rw [List.length_take] at x
  rw [List.length_drop] at y
  change lo ≤ i ∧ i + hi ≤ xs.length
  omega

theorem front_grows (c : Price P a) (xs : List T) {i j : Nat} (l : i ≤ j)
    (h : P (xs.take i)) : P (xs.take j) := by
  obtain ⟨z,ok⟩ := c.2.2.1
  refine ok _ _ ?_ h
  intro x m
  right
  apply List.mem_of_mem_take (i:=i)
  rwa [List.take_take,Nat.min_eq_left l]

theorem back_grows (c : Price P a) (xs : List T) {i j : Nat} (l : i ≤ j)
    (h : P (xs.drop j)) : P (xs.drop i) := by
  obtain ⟨z,ok⟩ := c.2.2.1
  refine ok _ _ ?_ h
  intro x m
  right
  apply List.mem_of_mem_drop (i:=j-i)
  rwa [List.drop_drop,Nat.add_sub_of_le l]

theorem between_law : BetweenLaw := by
  intro S A B _ _ p q xs lo hi i x y l
  exact ⟨front_grows p xs l.1 x.1, back_grows q xs l.2 y.2⟩

theorem blank_law : BlankLaw := by
  intro S A B r _ p _ m
  obtain ⟨z,ok⟩ := p.2.2.1
  refine ⟨List.replicate m z,List.length_replicate,?_⟩
  intro i h
  have too := p.2.1 [] (ok _ _ (fun _ e =>
    Or.inl (List.mem_replicate.mp (List.mem_of_mem_take e)).2) h.1)
  exact Nat.not_lt_of_ge too p.1

theorem left_stop (price : Price P a) (k : Nat) (bound : a ≤ k) :
    ∃ x : List T, x.length=k ∧ P x ∧
       ∀ i, P (x.take i) → k ≤ i := by
  obtain ⟨z,ok⟩ := price.2.2.1
  obtain ⟨r,len,good⟩ := price.2.2.2
  let pad := List.replicate (k-a) z
  have plen : pad.length=k-a := List.length_replicate
  refine ⟨pad ++ r,by rw [List.length_append,plen,len]; omega,
    ok r _ (fun _ h => Or.inr (List.mem_append_right _ h)) good,?_⟩
  intro i hi
  rw [List.take_append] at hi
  have n := price.2.1 (r.take (i-pad.length)) (ok _ _ (by
    intro y e
    rcases List.mem_append.mp e with x|x
    · exact Or.inl (List.mem_replicate.mp (List.mem_of_mem_take x)).2
    · exact Or.inr x) hi)
  rw [List.length_take] at n
  have pos := price.1
  omega

theorem right_stop (price : Price Q b) (k : Nat) (bound : b ≤ k) :
    ∃ x : List T, x.length=k ∧ Q x ∧
       ∀ i, Q (x.drop i) → i = 0 := by
  obtain ⟨z,ok⟩ := price.2.2.1
  obtain ⟨r,len,good⟩ := price.2.2.2
  let pad := List.replicate (k-b) z
  have plen : pad.length=k-b := List.length_replicate
  refine ⟨r ++ pad,by rw [List.length_append,plen,len]; omega,
    ok r _ (fun _ h => Or.inr (List.mem_append_left _ h)) good,?_⟩
  intro i hi
  rw [List.drop_append] at hi
  have n := price.2.1 (r.drop i) (ok _ _ (by
    intro y e
    rcases List.mem_append.mp e with x|x
    · exact Or.inr x
    · exact Or.inl (List.mem_replicate.mp (List.mem_of_mem_drop x)).2) hi)
  rw [List.length_drop] at n
  have pos := price.1
  omega

theorem window (p : Price P a) (q : Price Q b) (m i j : Nat)
    (low : a ≤ i) (ord : i ≤ j) (top : j+b ≤ m) :
    ∃ xs : List T, xs.length=m ∧ ∀ k, success P Q xs k ↔ i ≤ k ∧ k ≤ j := by
  obtain ⟨x,lx,px,early⟩ := left_stop p i low
  obtain ⟨y,ly,qy,late⟩ := right_stop q (m-j) (by omega)
  obtain ⟨z,_⟩ := p.2.2.1
  let w := List.replicate (j-i) z
  have first : (x++w).length=j := by
    rw [List.length_append,lx,show w.length=j-i from List.length_replicate];omega
  let xs := (x++w)++y
  have front : xs.take i=x := by
    unfold xs;rw [List.append_assoc,←lx,List.take_left]
  have back : xs.drop j=y := by
    unfold xs; rw [← first,List.drop_left]
  refine ⟨xs,by unfold xs;rw [List.length_append,first,ly];omega,?_⟩
  intro k
  constructor
  · rintro ⟨hk,dk⟩
    constructor
    · by_cases smaller : k ≤ i
      · apply early
        rw [←front,List.take_take,Nat.min_eq_left smaller];exact hk
      · omega
    · by_cases e : j ≤ k
      · have t : k-j=0 := by
          apply late
          rw [←back,List.drop_drop,Nat.add_sub_of_le e];exact dk
        omega
      · omega
  · rintro ⟨u,v⟩
    exact ⟨front_grows p xs u (front.symm ▸ px),back_grows q xs v (back.symm ▸ qy)⟩

theorem interval_law : IntervalLaw := by
  intro S A B r s p q m i j le
  constructor
  · rintro ⟨u,v⟩
    exact window p q m i j u le v
  · rintro ⟨xs,len,pass⟩
    have x := space_law _ _ _ _ _ p q xs i ((pass i).mpr ⟨Nat.le_refl _,le⟩)
    have y := space_law _ _ _ _ _ p q xs j ((pass j).mpr ⟨le,Nat.le_refl _⟩)
    change width xs=m at len
    rw [len] at y
    exact ⟨x.1,y.2⟩
end Parcel
