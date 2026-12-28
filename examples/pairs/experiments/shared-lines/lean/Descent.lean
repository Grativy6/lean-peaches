import Arrows
namespace Logbook

-- d is an upper label with room for the most negative feasible
-- distance. An update below zero supplies a negative closed walk.
def home (n : Nat) (e : Graph) :=
  ∀ i, i≤n → ∃ p q, Route e i 0 p q ∧ p≤q+n
def mass : Nat → Label → Nat
  | 0,_ => 0
  | n+1,h => mass n h+h n
def changeAt (h : Label) (i v : Nat) : Label :=
  fun j => if i=j then v else h j

variable {e : Graph} {n x y i v p q : Nat} {h : Label}

theorem drop (hi : i<n) (lt : v<h i) : mass n (changeAt h i v)<mass n h := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [mass,mass]
    by_cases atEnd : i=n
    · subst i
      have older : ∀ k, k≤n → mass k (changeAt h n v)=mass k h := by
        intro k;induction k with
        | zero => intro _;rfl
        | succ k step =>
          intro u;rw [mass,mass,step (by omega)]
          simp [changeAt,show n≠k by omega]
      rw [older n (by omega)]
      simp [changeAt,lt]
    · have lower := ih (by omega)
      rw [show changeAt h i v n=h n by simp [changeAt,atEnd]];omega

theorem descend (valid : legal n e) (back : home n e) (achieved : exactAt n e h)
    (first : h 0≤n) (a : (x,y,p,q)∈e) (lower : h x+p<h y+q) :
    impossible e ∨ ∃ z, exactAt n e z ∧ z 0≤n ∧ mass (n+1) z<mass (n+1) h := by
  obtain ⟨hx,hy⟩ := valid _ _ _ _ a
  obtain ⟨c,d,path,eq⟩ := achieved x hx
  have step := Route.add path a
  by_cases under : h x+p<q
  · obtain ⟨u,w,ret,cheap⟩ := back y hy
    exact Or.inl ⟨0,_,_,join step ret,by omega⟩
  let v := h x+p-q
  have lt : v<h y := by omega
  right;refine ⟨changeAt h y v,?_,?_,drop (by omega) lt⟩
  · intro i hi
    unfold changeAt;split
    · rename_i t;subst i;exact ⟨_,_,step,by omega⟩
    · exact achieved i hi
  · unfold changeAt;split <;> first | omega | subst y;omega

theorem solve (valid : legal n e) (back : home n e)
    (init : exactAt n e h) (cap : h 0≤n) :
    impossible e ∨ ∃ z, optimal n e z := by
  generalize bound : mass (n+1) h=fuel
  induction fuel using Nat.strongRecOn generalizing h with
  | ind m ih =>
    rcases detect e h with done|⟨x,y,p,q,a,below⟩
    · obtain ⟨p,q,l,cost⟩ := init 0 (Nat.zero_le _)
      have lo := debit done l
      exact Or.inr ⟨h,by omega,done,init⟩
    rcases descend valid back init cap a below with bad|⟨d,real,cheap,less⟩
    · exact Or.inl bad
    · exact ih _ (by rw [←bound];exact less) real cheap rfl
end Logbook
