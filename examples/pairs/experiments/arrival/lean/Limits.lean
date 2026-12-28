import Profiles
namespace Menu
open Damage SevenDesk SevenDesk.Site
set_option maxHeartbeats 1200000

theorem partition (gs : List Row) (i j : Site) :
    col i j gs + lost i j gs=gs.length := by
  unfold col
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [gap,lost,List.length_cons,change,miss]
    split <;> omega

theorem oneBound (gs : List Row) (k : Nat) (adm : fits k gs) (lk : k≤1) :
    col ab p gs + col ac p gs + col ad p gs + col bc p gs + col bd p gs + col cd p gs ≤
      k*gs.length := by
  induction gs with
  | nil => simp [col,gap]
  | cons g gs ih =>
    have u : load g≤k := by
      obtain ⟨a,b,c,d,h,rfl⟩ := adm g (by simp)
      match k with
      | 0 =>
        obtain ⟨_,h⟩ := h
        have all : a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by omega
        rcases all with ⟨rfl,rfl,rfl,rfl⟩
        decide
      | 1 => exact singleRow _ ⟨a,b,c,d,h,rfl⟩
      | k+2 => omega
    have v := ih (fun f r => adm _ (List.mem_cons_of_mem _ r))
    simp only [List.length_cons,Nat.mul_succ,col,gap,load] at u v ⊢
    omega

theorem assign (gs : List Row) (h : fits 2 gs) :
    ∃ f : Fin 6 → Nat,
      gs.length=f 0+f 1+f 2+f 3+f 4+f 5 ∧
      ∀ i j : Fin 6,i≠j → f i+f j≤edge i j gs := by
  induction gs with
  | nil => exact ⟨fun _ => 0,rfl,fun _ _ _ => Nat.zero_le _⟩
  | cons g gs ih =>
    obtain ⟨u,tie⟩ := doubleRow g (h g (by simp))
    obtain ⟨f,len,bound⟩ := ih (fun _ v => h _ (List.mem_cons_of_mem _ v))
    refine ⟨fun i => f i + if u=i then 1 else 0,?_,?_⟩
    · have six : ∀ t : Fin 6, t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 := by decide
      rcases six u with rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [len] <;> omega
    intro i j ne
    have a := bound i j ne
    unfold edge at a ⊢
    rw [lost]
    by_cases l : u=i
    · subst u
      have e := tie j ne
      simp [ne,e]
      omega
    by_cases r : u=j
    · subst u
      have e := tie i (Ne.symm ne)
      rw [sym j i] at e
      simp [l,e]
      omega
    simp [l,r]
    omega

theorem sixBound (f : Fin 6 → Nat) (m : Nat) (h : ∀ i j,i≠j → f i+f j≤m) :
    f 0+f 1+f 2+f 3+f 4+f 5 ≤ 6*(m/2)+m%2 := by
  have h01 := h 0 1 (by decide)
  have h02 := h 0 2 (by decide)
  have h03 := h 0 3 (by decide)
  have h04 := h 0 4 (by decide)
  have h05 := h 0 5 (by decide)
  have h12 := h 1 2 (by decide)
  have h13 := h 1 3 (by decide)
  have h14 := h 1 4 (by decide)
  have h15 := h 1 5 (by decide)
  have h23 := h 2 3 (by decide)
  have h24 := h 2 4 (by decide)
  have h25 := h 2 5 (by decide)
  have h34 := h 3 4 (by decide)
  have h35 := h 3 5 (by decide)
  have h45 := h 4 5 (by decide)

  by_cases a : m/2 < f 0
  · omega
  by_cases b : m/2 < f 1
  · omega
  by_cases c : m/2 < f 2
  · omega
  by_cases d : m/2 < f 3
  · omega
  by_cases e : m/2 < f 4
  · omega
  by_cases r : m/2 < f 5 <;> omega

theorem twoBound {gs : List Row} {n m : Nat} (h : Safe 2 n m gs) :
    n ≤ 6*(m/2)+m%2 := by
  obtain ⟨f,len,b⟩ := assign gs h.1
  rw [←h.2.1,len]
  apply sixBound
  exact fun i j v => Nat.le_trans (b i j v) (h.2.2 _ _ (different i j))

def x (l : List Row) := lost bc bd l + lost ab p l + lost ac ad l
def y (l : List Row) := lost ab cd l + lost ac bd l + lost ad bc l
def z (l : List Row) := lost cd p l + lost ac bc l + lost ad bd l

theorem triples (gs : List Row) (h : fits 3 gs) :
    gs.length≤ x gs/2 + y gs/2 + z gs/2 := by
  induction gs with
  | nil => decide
  | cons g l ih =>
    have t := tripleRow g (h g (by simp))
    specialize ih (fun _ a => h _ (List.mem_cons_of_mem _ a))
    have xx : x (g::l)=first g+x l := by simp only [x,first,lost];omega
    have yy : y (g::l)=second g+y l := by simp only [y,second,lost];omega
    have zz : z (g::l)=third g+z l := by simp only [z,third,lost];omega
    rw [List.length_cons,xx,yy,zz]
    rcases t with t|t|t <;> omega

theorem threeBound {gs : List Row} {n m : Nat} (h : Safe 3 n m gs) :
    n≤9*(m/2)+3*(m%2) := by
  obtain ⟨l,r,b⟩ := h
  have xx : x gs≤3*m := by
    unfold x
    have u := b bc bd (by decide)
    have v := b ab p (by decide)
    have w := b ac ad (by decide)
    omega
  have yy : y gs≤3*m := by
    unfold y
    have u := b ab cd (by decide)
    have v := b ac bd (by decide)
    have w := b ad bc (by decide)
    omega
  have zz : z gs≤3*m := by
    unfold z
    have u := b cd p (by decide)
    have v := b ac bc (by decide)
    have w := b ad bd (by decide)
    omega
  have money (a : Nat) (v : a≤3*m) : a/2 ≤ m + m/2 := by
    have w := Nat.div_le_div_right v (c:=2)
    omega
  have t := triples gs l
  have a := money _ xx
  have c := money _ yy
  have d := money _ zz
  omega
end Menu
