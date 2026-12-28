import SharedFault

namespace Report7
open SevenDesk SevenDesk.Site Cases7 SharedFault

inductive Example where
  | rivalRows | sameShape | sameAnswer
open Example

def incoming : Example → Row
  | rivalRows => received
  | sameShape => porch
  | sameAnswer => equalQ
def last : Example → ℤ
  | rivalRows => 797
  | sameShape => 783
  | sameAnswer => 765
def actual (e : Example) (b : Bool) : Row :=
  match e with
  | rivalRows => rival b
  | sameShape => porch
  | sameAnswer => equalQ
def trail : Example → Tag
  | rivalRows => [false,false,false]
  | sameShape => [false,true,true]
  | sameAnswer => [false,true,false]
def intact : Example → Bool → Bool
  | rivalRows,_ => false
  | sameShape,b => b
  | sameAnswer,_ => true

def admits (e : Example) (n : ℕ) (b : Bool) (y : Row) :=
  fits (incoming e) (last e) ((trail e).take n) (List.replicate n b) b y

def survives (e : Example) (n : ℕ) (b : Bool) :=
  match e with
  | rivalRows => n=0 ∨ b=false
  | sameShape => n≤1 ∨ b=true
  | sameAnswer => n≤2 ∨ b=false

theorem available (e : Example) (b : Bool) :
    possible (incoming e) (last e) b (actual e b) := by
  cases e with
  | rivalRows => exact allowed b
  | sameShape => exact ⟨CutPairs.balanced _,Or.inl rfl⟩
  | sameAnswer => exact ⟨CutPairs.balanced _,Or.inl rfl⟩

theorem real (e : Example) (b : Bool) : CutPairs.realized (actual e b) := by
  cases e <;> cases b <;> first
    | exact vectors.1
    | exact vectors.2.1
    | exact vectors.2.2

theorem clean (e : Example) (b : Bool) :
    displayed (incoming e) (last e) b (actual e b) ↔ intact e b=true := by
  cases e <;> cases b <;> first
    | exact iff_of_true ⟨rfl,rfl⟩ rfl
    | apply iff_of_false _ (by decide)
      rintro ⟨h,q⟩
      first
        | exact (by decide : (22:ℤ)≠24) (congrFun h ab)
        | exact (by decide : (71:ℤ)≠73) (congrFun h p)
        | exact (by decide : (783:ℤ)≠797) q

theorem costs (e : Example) (n : ℕ) (b : Bool) (bound : n≤3) :
    ((List.take n (trail e)).length = (List.replicate n b).length) ∧
      errors ((trail e).take n) (List.replicate n b)≤1 ∧
      (0<errors ((trail e).take n) (List.replicate n b) → intact e b=true)
    ↔ survives e n b := by
  have h : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
  rcases h with rfl|rfl|rfl|rfl <;> cases e <;> cases b <;> unfold survives <;> decide

theorem matrix (e : Example) (n : ℕ) (b : Bool) (y : Row) (bound : n≤3) :
    admits e n b y ↔ survives e n b ∧ y=actual e b := by
  have h := available e b
  constructor
  · intro ok
    have eq := unique ok.1 h
    subst y
    exact ⟨(costs e n b bound).mp
      ⟨ok.2.1,ok.2.2.1,fun pay => (clean e b).mp (ok.2.2.2 pay)⟩,rfl⟩
  · rintro ⟨w,rfl⟩
    obtain ⟨l,i,u⟩ := (costs e n b bound).mpr w
    exact ⟨h,l,i,fun pay => (clean e b).mpr (u pay)⟩

def allShapes (g : Row) := ∀ x q b c y z,
  possible x q b y → possible x q c z → SevenDesk.read g y=SevenDesk.read g z → geometry y z

theorem test (g : Row) : allShapes g ↔ CutPairs.protects g := by
  constructor
  · exact fun h x q b c y z _ _ => h x q b c y z
  · intro ok x q b c y z a h e
    rw [match_check ((CutPairs.exactly g).mp ok) a h (fun _ => e)]
    exact fun _ _ => rfl

theorem key :
    SevenDesk.read (mark 1 (-2) (-2) 3) porch=233 ∧
    SevenDesk.read (mark 1 (-2) (-2) 3) dust=229 := ⟨rfl,rfl⟩

end Report7
