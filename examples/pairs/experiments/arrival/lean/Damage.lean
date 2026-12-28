import CutPairs
namespace Damage
open SevenDesk CutPairs

def change (a b : ℤ) : Nat := if a=b then 0 else 1
def gap (x y : Row → ℤ) : List Row → Nat
  | [] => 0
  | g::tail => change (x g) (y g) + gap x y tail
def col (i j : Site) := gap (fun g => g i) (fun g => g j)
def fromRow (y : Row) (g : Row) := read g y

-- Each entry is a reported integer or an explicit blank. A report costs
-- one replacement only if it differs from the corresponding measurement.
def accepts (x : Row → ℤ) : List Row → List (Option ℤ) → Nat → Nat → Prop
  | [], [], _, _ => True
  | _::tail, none::rest, t, e => 0<e ∧ accepts x tail rest t (e-1)
  | g::tail, some v::rest, t, e =>
      change (x g) v ≤ t ∧ accepts x tail rest (t-change (x g) v) e
  | _, _, _, _ => False

theorem shared (x y : Row → ℤ) (gs : List Row) (t u e : Nat) :
    (∃ r, accepts x gs r t e ∧ accepts y gs r u e) ↔ gap x y gs ≤ t+u+e := by
  induction gs generalizing t u e with
  | nil => exact ⟨fun _ => Nat.zero_le _,fun _ => ⟨[],trivial,trivial⟩⟩
  | cons g gs ih =>
    rw [gap]
    constructor
    · rintro ⟨r,ha,hb⟩
      match r with
      | [] => exact False.elim ha
      | none::r =>
        have h := (ih _ _ _).mp ⟨r,ha.2,hb.2⟩
        have a := ha.1
        have v : change (x g) (y g)≤1 := by unfold change;split <;> omega
        omega
      | some v::r =>
        have h := (ih _ _ _).mp ⟨r,ha.2,hb.2⟩
        have a := ha.1
        have b := hb.1
        have triangle : change (x g) (y g) ≤ change (x g) v + change (y g) v := by
          unfold change
          split_ifs <;> omega
        omega
    · intro h
      by_cases same : x g=y g
      · have step : change (x g) (y g)=0 := by simp [change,same]
        obtain ⟨r,a,b⟩ := (ih t u e).mpr (by omega)
        exact ⟨some (x g)::r,by simpa [accepts,change,same] using a,
          by simpa [accepts,change,same] using b⟩
      have step : change (x g) (y g)=1 := by simp [change,same]
      by_cases ht : 0<t
      · obtain ⟨r,a,b⟩ := (ih (t-1) u e).mpr (by omega)
        exact ⟨some (y g)::r,⟨by omega,by rwa [step]⟩,
          by simpa [accepts,change] using b⟩
      by_cases hu : 0<u
      · obtain ⟨r,a,b⟩ := (ih t (u-1) e).mpr (by omega)
        exact ⟨some (x g)::r,by simpa [accepts,change] using a,
          ⟨by simp [change,Ne.symm same];omega,by simpa [change,Ne.symm same] using b⟩⟩
      obtain ⟨r,a,b⟩ := (ih t u (e-1)).mpr (by omega)
      exact ⟨none::r,⟨by omega,a⟩,⟨by omega,b⟩⟩

def separates (gs : List Row) (d : Nat) :=
  ∀ i j : Site, i≠j → d ≤ col i j gs

def protect (gs : List Row) (t e : Nat) :=
  ∀ x q b c y z r, possible x q b y → possible x q c z →
    accepts (fromRow y) gs r t e → accepts (fromRow z) gs r t e → geometry y z

def physicalTest (gs : List Row) (t e : Nat) :=
  ∀ x q b c y z r, realized y → realized z → possible x q b y → possible x q c z →
    accepts (fromRow y) gs r t e → accepts (fromRow z) gs r t e → geometry y z

theorem gap_eq (i j : Site) (y z : Row) (h : ∀ g, read g y=read g z ↔ g i=g j)
    (gs : List Row) : gap (fromRow y) (fromRow z) gs=col i j gs := by
  unfold col
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [gap,gap,ih]
    have e := h g
    simp only [change,fromRow,e]

theorem need (gs : List Row) (t e : Nat) (ok : physicalTest gs t e) :
    separates gs (2*t+e+1) := by
  intro i j ne
  obtain ⟨l,r,a,b,u,h⟩ := rivals i j
  apply Nat.lt_of_not_le
  intro bad
  obtain ⟨w,v,k⟩ := (shared (fromRow (shape (porch i j))) (fromRow (shape (dust i j)))
      gs t t e).mpr (by rw [gap_eq i j _ _ h];omega)
  exact ne (u (agreement a.1 b.1 (ok _ _ _ _ _ _ _ l r a b v k)))

theorem enough (gs : List Row) (t e : Nat) (ok : separates gs (2*t+e+1)) :
    protect gs t e := by
  intro x q b c y z r a h left right
  obtain ⟨i,yy,_⟩ := restore a
  obtain ⟨j,zz,_⟩ := restore h
  have same : y=z := by
    by_cases zero : total x=0
    · rw [yy,zz]
      funext s; simp [bump,zero]
    have transfer : ∀ g,read g y=read g z ↔ g i=g j := by
      intro g
      rw [yy,zz,SevenDesk.price,SevenDesk.price]
      constructor
      · intro e
        exact mul_left_cancel₀ (neg_ne_zero.mpr zero) (show (-total x)*g i=(-total x)*g j by omega)
      · intro e;rw [e]
    have hgap := (shared (fromRow y) (fromRow z) gs t t e).mp ⟨r,left,right⟩
    rw [gap_eq i j y z transfer] at hgap
    by_cases eq : i=j
    · rw [yy,zz,eq]
    have := ok i j eq
    omega
  exact fun s _ => congrFun same s

theorem price (gs : List Row) (t e : Nat) : protect gs t e ↔ separates gs (2*t+e+1) :=
  ⟨fun h => need gs t e (fun _ _ _ _ _ _ _ _ _ => h _ _ _ _ _ _ _), enough gs t e⟩
theorem actual (gs : List Row) (t e : Nat) : physicalTest gs t e ↔ separates gs (2*t+e+1) :=
  ⟨need gs t e,fun h _ _ _ _ _ _ _ _ _ => enough gs t e h _ _ _ _ _ _ _⟩
end Damage
