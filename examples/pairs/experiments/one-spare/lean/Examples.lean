import Capacity
namespace Rack

def checkAll : Nat → (Nat → Bool) → Bool
  | 0,_ => true
  | n+1,f => checkAll n f && f n

theorem checked {n : Nat} {f : Nat → Bool} (ok : checkAll n f=true) :
    ∀ x, x<n → f x=true := by
  induction n with
  | zero => intro x hx;omega
  | succ n ih =>
    rw [checkAll,Bool.and_eq_true] at ok
    intro x hx
    by_cases eq : x=n
    · subst x;exact ok.2
    · exact ih ok.1 _ (by omega)

def on (xs : List Nat) : SetOf := fun i => xs.contains (i+1)
def grid (masks : List Nat) : Hits :=
  fun i j => decide ((masks.getD i 0 / 2^j) % 2 = 1)

-- Bit zero is Q=349, then 353, 357, 373. Lists use printed IDs starting at 1.
def meter := grid [9,11,8,2,11,11,6,13,7,4,14,11,1,2,11,13,4,4,13,6,11]
def four := on [2,8,9,11]
def six := on [2,5,6,10,17,18]
def nine := on [1,2,3,4,10,13,14,17,18]

theorem legalGrid : proper 21 4 meter := by
  have c : checkAll 21 (fun i => decide (1≤size 4 (holes meter i)))=true := by decide +kernel
  exact fun i hi => of_decide_eq_true (checked c i hi)

theorem hitsEach (a : SetOf)
    (ok : checkAll 4 (fun j => decide (count 21 meter a j=3))=true) :
    safe 21 4 meter (uniformNeed 3) a ∧ tight 21 4 meter (uniformNeed 3) a := by
  have every : ∀ j, j<4 → count 21 meter a j=3 :=
    fun j hj => of_decide_eq_true (checked ok _ hj)
  refine ⟨fun j hj => Nat.le_of_eq (every j hj).symm,?_⟩
  have hit : checkAll 21 (fun i => meter i 0 || meter i 1 || meter i 2 || meter i 3)=true :=
    by decide +kernel
  intro x hx _
  have row := checked hit x hx
  simp only [Bool.or_eq_true] at row
  rcases row with ((h|h)|h)|h
  · exact ⟨0,by decide,h,every 0 (by decide)⟩
  · exact ⟨1,by decide,h,every 1 (by decide)⟩
  · exact ⟨2,by decide,h,every 2 (by decide)⟩
  · exact ⟨3,by decide,h,every 3 (by decide)⟩

theorem best : shortest 21 4 meter (uniformNeed 3) four ∧ uniform 21 4 meter four :=
  full (q:=1) legalGrid (by decide) (hitsEach four (by decide +kernel)).1 (by decide +kernel)

theorem examples :
    (safe 21 4 meter (uniformNeed 3) six ∧ tight 21 4 meter (uniformNeed 3) six) ∧
    (safe 21 4 meter (uniformNeed 3) nine ∧ tight 21 4 meter (uniformNeed 3) nine) ∧
    size 21 four=4 ∧ size 21 six=6 ∧ size 21 nine=9 ∧
    fresh 21 six four=3 ∧ fresh 21 nine four=3 :=
  ⟨hitsEach six (by decide +kernel),hitsEach nine (by decide +kernel),by decide +kernel⟩

theorem bothPaths :
    route 21 4 meter (uniformNeed 3) true 3 six four ∧
    route 21 4 meter (uniformNeed 3) true 3 nine four := by
  have two : ∀ a, safe 21 4 meter (uniformNeed 3) a → fresh 21 a four=3 →
      route 21 4 meter (uniformNeed 3) true 3 a four := by
    intro a ok len
    exact travel ok best.1.1 (best.1.2 _ ok)
      (fun i hi v _ => best.2 i hi v) (fun _ => best) len
  exact ⟨two _ examples.1.1 (by decide +kernel),two _ examples.2.1.1 (by decide +kernel)⟩

-- Counterexample to an unrestricted swap. The first three items cover
-- three disjoint pairs. The last two cover alternate positions.
def cross := grid [3,12,48,21,42]
def old := on [1,2,3]
def new := on [4,5]

theorem crossGood : safe 5 6 cross (uniformNeed 1) old ∧ safe 5 6 cross (uniformNeed 1) new ∧
    size 5 new < size 5 old := by
  have v : ∀ a, checkAll 6 (fun j => decide (1≤count 5 cross a j))=true →
      safe 5 6 cross (uniformNeed 1) a := fun _ ok j hj => of_decide_eq_true (checked ok j hj)
  exact ⟨v _ (by decide +kernel),v _ (by decide +kernel),by decide⟩

theorem blocked : ¬∃ b, hop 5 old b ∧ safe 5 6 cross (uniformNeed 1) b := by
  rintro ⟨b,⟨len,x,hx,ax,bx,under⟩,ok⟩
  have item : (b 3=true ∧ b 4=false) ∨ (b 3=false ∧ b 4=true) := by
    have : x=3 ∨ x=4 := by
      have a0 : old 0=true := by decide
      have a1 : old 1=true := by decide
      have a2 : old 2=true := by decide
      by_cases x0 : x=0
      · subst x;simp [a0] at ax
      by_cases x1 : x=1
      · subst x;simp [a1] at ax
      by_cases x2 : x=2
      · subst x;simp [a2] at ax
      omega
    rcases this with rfl|rfl
    · left;refine ⟨bx,?_⟩
      cases e:b 4
      · rfl
      · have k := under 4 (by decide) e
        have no : add old 3 4=false := by decide
        rw [no] at k;contradiction
    · right;refine ⟨?_,bx⟩
      cases e:b 3
      · rfl
      · have k := under 3 (by decide) e
        have no : add old 4 3=false := by decide
        rw [no] at k;contradiction
  have h0 := ok 0 (by decide)
  have h1 := ok 1 (by decide)
  have h2 := ok 2 (by decide)
  have h3 := ok 3 (by decide)
  have h4 := ok 4 (by decide)
  have h5 := ok 5 (by decide)
  have ls : size 5 old=3 := by decide
  rw [ls] at len
  simp only [size,count,uniformNeed,supporters] at h0 h1 h2 h3 h4 h5 len
  rcases item with ⟨u,v⟩|⟨u,v⟩ <;>
    cases a:b 0 <;> cases c:b 1 <;> cases d:b 2 <;>
      simp [a,c,d,u,v,bit,cross,grid,List.getD] at len h0 h1 h2 h3 h4 h5
end Rack
