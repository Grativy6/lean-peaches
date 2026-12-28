import Price
namespace Trust
open Warning Tally Clock

-- Use the histories themselves to name the slots of an arbitrary optimum.
def loc (L : Machine) (x y : Nat) := if x=y then after L [y] else starts L x y
def full (n : Nat) (L : Machine) :=
  ∀ q, q<1+n*n → q=L.start ∨ ∃ i j, i<n ∧ j<n ∧ q=loc L i j

variable {n q x y z i : Nat} {r : Bool} {L : Machine}

theorem complete (ok : correct n r L) (fit : bounded n (1+n*n) L)
    (enough : 5≤n) : full n L := by
  have all := paidUp ok (Nat.le_antisymm (bound ok fit) (arithmetic ok fit enough))
  intro q hq
  by_cases start : q=L.start
  · exact Or.inl start
  right
  apply Classical.byContradiction
  intro no
  have not : ∀ a, a<n → ∀ b, b<n → loc L a b≠q :=
    fun a ha b hb eq => no ⟨a,b,ha,hb,eq.symm⟩
  have zero : ∀ a, a<n → ∀ b, b<n → pay n L q a b=0 := by
    intro a ha b hb
    have l := not _ ha _ hb
    have v := not _ hb _ ha
    by_cases e : a=b
    · subst b;simp [loc] at l;simp [pay,one,l]
    · simp [loc,e,Ne.symm e] at l v
      have ne : starts L a b≠starts L b a := optimal ok fit enough a ha b hb e
      simp [pay,e,l,v,ne]
  have sq : square n (pay n L q)=0 := by
    have h : ∀ a, a<n → sum n (pay n L q a)=0 := by
      intro a ha;rw [Tally.same (zero a ha),constant,Nat.zero_mul]
    unfold square;rw [Tally.same h,constant,Nat.zero_mul]
  have u := all q hq
  simp [load,sq,one,Ne.symm start] at u

theorem profile (ok : correct n r L) (hx : x<n) (hy : y<n) (hi : i<n) :
    mark L (loc L x y) i=1 ↔ i=x ∨ i=y := by
  unfold loc
  by_cases e : x=y
  · subst y;simp [singleView ok hx _ hi]
  · simp only [e,↓reduceIte,pairView ok hx hy i hi,List.mem_cons,List.not_mem_nil,or_false];exact or_comm

theorem pairFound (ok : correct n r L) (all : full n L) (hq : q<1+n*n)
    (hx : x<n) (hy : y<n) (ne : x≠y) (a : mark L q x=1) (b : mark L q y=1) :
    q=loc L x y ∨ q=loc L y x := by
  rcases all q hq with start|⟨u,v,hu,hv,eq⟩
  · subst q;have := (startView ok x hx).mp a;contradiction
  · subst q
    have left := (profile ok hu hv hx).mp a
    have right := (profile ok hu hv hy).mp b
    grind

theorem alone (ok : correct n r L) (all : full n L) (hq : q<1+n*n)
    (hy : y<n) (yes : mark L q y=1)
    (only : ∀ j, j<n → mark L q j=1 → j=y) : q=loc L y y := by
  rcases all q hq with start|⟨u,v,hu,hv,eq⟩
  · subst q;have := (startView ok y hy).mp yes;contradiction
  · subst q
    have a := only u hu ((profile ok hu hv hu).mpr (Or.inl rfl))
    have b := only v hv ((profile ok hu hv hv).mpr (Or.inr rfl))
    rw [a,b]

theorem uniquePair (ok : correct n r L) (fit : bounded n (1+n*n) L) (enough : 5≤n)
    {u v : Nat} (hx : x<n) (hy : y<n) (hu : u<n) (hv : v<n)
    (same : loc L x y=loc L u v) : x=u ∧ y=v := by
  have e : ∀ i, i<n → (i=x ∨ i=y ↔ i=u ∨ i=v) := by
    intro i hi
    rw [←profile ok hx hy hi,same,profile ok hu hv hi]
  have h := e _ hx
  have j := e _ hy
  have k := e _ hu
  have l := e _ hv
  have no : x≠y → loc L x y≠loc L y x := by
    intro ne
    simp only [loc,ne,Ne.symm ne,↓reduceIte]
    exact optimal ok fit enough x hx y hy ne
  grind

theorem fourth (hx : x<n) (hy : y<n) (hz : z<n) (enough : 4≤n) :
    ∃ u, u<n ∧ u≠x ∧ u≠y ∧ u≠z := by
  apply Classical.byContradiction
  intro no
  have each : ∀ u, u<n → 1≤one x u+one y u+one z u := by
    intro u hu
    unfold one
    by_cases e : u=x ∨ u=y ∨ u=z
    · split <;> split <;> split <;> omega
    · exact False.elim (no ⟨u,hu,by omega,by omega,by omega⟩)
  have p := Tally.mono each
  rw [constant,Tally.add,Tally.add,Tally.unit _ hx,Tally.unit _ hy,Tally.unit _ hz] at p
  omega

-- Reverse order would force three possible repeats after a fresh outsider.
theorem latestPair (ok : correct n r L) (all : full n L) (fit : bounded n (1+n*n) L)
    (hq : q<1+n*n) (hx : x<n) (hy : y<n) (ne : x≠y)
    (a : mark L q x=1) (b : mark L q y=1)
    {t : List Nat} (v : valid n (y::t)) (good : lawful r 2 (y::t))
    (eq : after L (y::t)=q) {u : Nat} (hu : u<n) (ux : u≠x) (uy : u≠y)
    (fresh : u∉t) : q=loc L x y := by
  rcases pairFound ok all hq hx hy ne a b with done|wrong
  · exact done
  have rev : after L [x,y]=q := by rw [wrong,loc];simp [Ne.symm ne,starts]
  have va := valid_cons hu v
  have go : live r (y::t) u := allowedNew _ (by simp [fresh,uy])
  have old := push ok v good hu go (x:=y) rfl
  have other := push ok (valid_cons hx (head_valid hy)) (pair_safe r y x) hu
    (allowedNew _ (by simp [ux,uy])) (x:=x) rfl
  have cur := (canTell ok va ⟨good,go⟩ hu (newest _ _ _)).mpr (by simp)
  rw [eq] at old
  rw [rev] at other
  rw [after,eq] at cur
  rcases pairFound ok all (fit.2 _ _ hq hu) hx hy ne other old with p|p
  · rw [p,profile ok hx hy hu] at cur;omega
  · rw [p,profile ok hy hx hu] at cur;omega
end Trust
