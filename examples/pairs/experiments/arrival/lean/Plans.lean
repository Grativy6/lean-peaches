import Limits
namespace Menu
open Damage SevenDesk SevenDesk.Site
set_option maxHeartbeats 1800000

def Ready (k n m : Nat) := ∃ gs, Safe k n m gs
def Build (k n d : Nat) := ∃ gs : List Row, fits k gs ∧ gs.length=n ∧ separates gs d

def singles := [mark 1 (-1) 0 0,
  mark 1 0 (-1) 0,
  mark 1 0 0 (-1),
  mark 0 1 (-1) 0,
  mark 0 1 0 (-1),
  mark 0 0 1 (-1)]

theorem singlesOK : Ready 1 6 5 := by
  refine ⟨singles,?_,rfl,?_⟩
  · intro g mem
    simp [singles] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨1,(-1),0,0,by decide,rfl⟩
    · exact ⟨1,0,(-1),0,by decide,rfl⟩
    · exact ⟨1,0,0,(-1),by decide,rfl⟩
    · exact ⟨0,1,(-1),0,by decide,rfl⟩
    · exact ⟨0,1,0,(-1),by decide,rfl⟩
    · exact ⟨0,0,1,(-1),by decide,rfl⟩
  · intro i j ne
    cases i <;> cases j <;> first | contradiction | decide +kernel

def pairs := [mark 2 (-1) 0 (-1),
  mark 2 (-1) (-1) 0,
  mark 1 0 1 (-2),
  mark 1 (-1) 1 (-1),
  mark 1 (-1) (-1) 1,
  mark 0 1 1 (-2)]

theorem pairsOK : Ready 2 6 2 := by
  refine ⟨pairs,?_,rfl,?_⟩
  · intro g mem
    simp [pairs] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨2,(-1),0,(-1),by decide,rfl⟩
    · exact ⟨2,(-1),(-1),0,by decide,rfl⟩
    · exact ⟨1,0,1,(-2),by decide,rfl⟩
    · exact ⟨1,(-1),1,(-1),by decide,rfl⟩
    · exact ⟨1,(-1),(-1),1,by decide,rfl⟩
    · exact ⟨0,1,1,(-2),by decide,rfl⟩
  · intro i j ne
    cases i <;> cases j <;> first | contradiction | decide +kernel

def cycleNine := [mark 3 0 (-1) (-2),
  mark 3 (-1) 0 (-2),
  mark 3 (-1) (-1) (-1),
  mark 3 (-1) (-2) 0,
  mark 2 1 (-1) (-2),
  mark 2 1 (-2) (-1),
  mark 2 (-2) 1 (-1),
  mark 1 1 1 (-3),
  mark 0 3 (-1) (-2)]

theorem triplesOK : Ready 3 9 2 := by
  refine ⟨cycleNine,?_,rfl,?_⟩
  · intro g mem
    simp [cycleNine] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨3,0,(-1),(-2),by decide,rfl⟩
    · exact ⟨3,(-1),0,(-2),by decide,rfl⟩
    · exact ⟨3,(-1),(-1),(-1),by decide,rfl⟩
    · exact ⟨3,(-1),(-2),0,by decide,rfl⟩
    · exact ⟨2,1,(-1),(-2),by decide,rfl⟩
    · exact ⟨2,1,(-2),(-1),by decide,rfl⟩
    · exact ⟨2,(-2),1,(-1),by decide,rfl⟩
    · exact ⟨1,1,1,(-3),by decide,rfl⟩
    · exact ⟨0,3,(-1),(-2),by decide,rfl⟩
  · intro i j ne
    cases i <;> cases j <;> first | contradiction | decide +kernel

def bonus := [mark 3 (-1) (-1) (-1),
  mark 2 (-2) 1 (-1),
  mark 1 1 1 (-3)]

theorem bonusOK : Ready 3 3 1 := by
  refine ⟨bonus,?_,rfl,?_⟩
  · intro g mem
    simp [bonus] at mem
    rcases mem with rfl|rfl|rfl
    · exact ⟨3,(-1),(-1),(-1),by decide,rfl⟩
    · exact ⟨2,(-2),1,(-1),by decide,rfl⟩
    · exact ⟨1,1,1,(-3),by decide,rfl⟩
  · intro i j ne
    cases i <;> cases j <;> first | contradiction | decide +kernel

def totalRow := [mark 1 (-2) (-2) 3]

theorem totalRowOK : Ready 4 1 0 := by
  refine ⟨totalRow,?_,rfl,?_⟩
  · intro g mem
    simp [totalRow] at mem
    subst g
    exact ⟨1,(-2),(-2),3,by decide,rfl⟩
  · intro i j ne
    cases i <;> cases j <;> first | contradiction | decide +kernel

theorem empty (k : Nat) : Ready k 0 0 :=
  ⟨[],fun _ h => by contradiction,rfl,fun _ _ _ => Nat.le_refl 0⟩

theorem join {k n m r s : Nat} (a : Ready k n m) (b : Ready k r s) : Ready k (n+r) (m+s) := by
  obtain ⟨gs,ok,len,h⟩ := a
  obtain ⟨zs,ok',len',h'⟩ := b
  refine ⟨gs++zs,?_,by simp [len,len'],?_⟩
  · intro g mem
    rcases List.mem_append.mp mem with l|l
    · exact ok _ l
    · exact ok' _ l
  · intro i j ne
    have add : ∀ l : List Row, lost i j (l++zs)=lost i j l + lost i j zs := by
      intro l
      induction l <;> simp_all [lost,Nat.add_assoc]
    rw [add]
    exact Nat.add_le_add (h _ _ ne) (h' _ _ ne)

theorem copies {k n m : Nat} (h : Ready k n m) (a : Nat) : Ready k (n*a) (m*a) := by
  induction a with
  | zero => exact empty k
  | succ a ih =>
    rw [Nat.mul_succ,Nat.mul_succ]
    exact join ih h

theorem trim {k n m r d : Nat} (h : Ready k n m) (len : r≤n) (budget : d+m≤r) :
    Build k r d := by
  obtain ⟨l,u,v,w⟩ := h
  refine ⟨l.take r,fun g p => u g (List.mem_of_mem_take p),by rw [List.length_take,v,Nat.min_eq_left len],?_⟩
  intro i j ne
  have small : ∀ a (gs : List Row), lost i j (gs.take a)≤lost i j gs := by
    intro a
    induction a with
    | zero => intro gs;exact Nat.zero_le _
    | succ a ih =>
      intro gs
      cases gs with
      | nil => exact Nat.le_refl _
      | cons g gs =>
        simp only [List.take_succ_cons,lost]
        exact Nat.add_le_add_left (ih gs) _
  have cost := partition (l.take r) i j
  rw [List.length_take,v,Nat.min_eq_left len] at cost
  have t := small r l
  have f := w i j ne
  omega

theorem spendMore {k b n d : Nat} (h : Build k n d) (room : k≤b) : Build b n d := by
  obtain ⟨l,u,v,w⟩ := h
  refine ⟨l,?_,v,w⟩
  intro g t
  obtain ⟨a,e,c,d,⟨eq,r⟩,rfl⟩ := u g t
  exact ⟨a,e,c,d,⟨eq,by omega⟩,rfl⟩

theorem lowerLoss {k n d : Nat} {gs : List Row}
    (a : fits k gs) (b : gs.length=n) (h : separates gs d) :
    d≤n ∧ Safe k n (n-d) gs := by
  have upper := h ab p (by decide)
  have s := partition gs ab p
  refine ⟨by omega,a,b,?_⟩
  intro i j ne
  have t := h _ _ ne
  have r := partition gs i j
  omega

theorem canTwo (m : Nat) : Ready 2 (6*(m/2)+m%2) m := by
  have full := copies pairsOK (m/2)
  by_cases even : m%2=0
  · rw [even,Nat.add_zero]
    rwa [show 2*(m/2)=m by omega] at full
  have last : Ready 2 1 1 := by
    refine ⟨[mark 1 (-1) 0 0],?_,rfl,?_⟩
    · intro g u
      simp at u
      subst g
      exact ⟨1,-1,0,0,by decide,rfl⟩
    · intro i j _
      simp only [lost,miss]
      split <;> omega
  have q := join full last
  rw [show 2*(m/2)+1=m by omega] at q
  rwa [show m%2=1 by omega]

theorem canThree (m : Nat) : Ready 3 (9*(m/2)+3*(m%2)) m := by
  have p := join (copies triplesOK (m/2)) (copies bonusOK (m%2))
  rwa [show 2*(m/2)+1*(m%2)=m by omega] at p

def twoFee (d : Nat) := d + 2*((d+3)/4)
def threeFee (d : Nat) := d + (d+6)/7 + (d+4)/7
def cost (k d : Nat) : Nat := if k≤1 then 6*d else if k=2 then twoFee d else if k=3 then threeFee d else d

theorem two (d n : Nat) : Build 2 n d ↔ twoFee d≤n := by
  unfold twoFee
  constructor
  · rintro ⟨l,u,v,w⟩
    obtain ⟨h,s⟩ := lowerLoss u v w
    have b := twoBound s
    omega
  · intro ok
    exact trim (canTwo (n-d)) (by omega) (by omega)

theorem three (d n : Nat) : Build 3 n d ↔ threeFee d≤n := by
  unfold threeFee
  constructor
  · rintro ⟨l,u,v,w⟩
    obtain ⟨h,s⟩ := lowerLoss u v w
    have b := threeBound s
    omega
  · intro ok
    exact trim (canThree (n-d)) (by omega) (by omega)

theorem single (k d n : Nat) (a : k≤1) (b : 0<d) :
    Build k n d ↔ 0<k ∧ 6*d≤n := by
  constructor
  · rintro ⟨l,u,v,w⟩
    have h := oneBound l k u a
    have g := w ab p (by decide)
    have f := w ac p (by decide)
    have e := w ad p (by decide)
    have c := w bc p (by decide)
    have i := w bd p (by decide)
    have j := w cd p (by decide)
    have k1 : k=1 := by
      by_cases K : k=0
      · simp [K] at h
        omega
      · omega
    rw [k1,Nat.one_mul] at h
    omega
  · rintro ⟨l,r⟩
    have k1 : k=1 := by omega
    subst k
    exact trim (join (copies singlesOK d) (copies (show Ready 1 1 1 from by
      refine ⟨[mark 1 (-1) 0 0],?_,rfl,?_⟩
      · intro g u
        simp at u
        subst g
        exact ⟨1,-1,0,0,by decide,rfl⟩
      · intro i j _
        simp only [lost,miss]
        split <;> omega) (n-6*d))) (by omega) (by omega)

theorem large (k d n : Nat) (h : 4≤k) : Build k n d ↔ d≤n := by
  constructor
  · rintro ⟨l,u,v,w⟩
    exact (lowerLoss u v w).1
  · intro b
    exact spendMore (trim (copies totalRowOK n) (by omega) (by omega)) h

theorem exactCost (k d n : Nat) (h : 0<d) : Build k n d ↔ 0<k ∧ cost k d≤n := by
  unfold cost
  split_ifs with h1 h2 h3
  · exact single _ _ _ h1 h
  · subst k;rw [two];omega
  · subst k;rw [three];omega
  · rw [large k d n (by omega)];omega

theorem coincidence (d : Nat) (h : 0<d) :
    twoFee d = threeFee d ↔ d=3 ∨ d=4 := by
  unfold twoFee threeFee
  omega
end Menu
