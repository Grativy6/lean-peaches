import Ticket
namespace Trust
open Warning Tally
variable {n m q x y z w : Nat} {r : Bool} {L : Machine}

theorem outside (small : degree n L q < n) : ∃ i, i<n ∧ mark L q i=0 := by
  apply Classical.byContradiction
  intro none
  have all : ∀ i, i<n → 1≤mark L q i := by
    intro i hi
    have u : mark L q i≠0 := fun e => none ⟨i,hi,e⟩
    omega
  have bound := Tally.mono all
  rw [constant,Nat.one_mul] at bound
  exact Nat.not_le_of_lt small bound

theorem large (hx : x<n) (hy : y<n) (hz : z<n) (hw : w<n)
    (xy : x≠y) (xz : x≠z) (xw : x≠w) (yz : y≠z) (yw : y≠w) (zw : z≠w)
    (a : mark L q x=1) (b : mark L q y=1) (c : mark L q z=1) (e : mark L q w=1) :
    4≤degree n L q := by
  have le : ∀ i, i<n → one x i+one y i+one z i+one w i ≤ mark L q i := by
    intro i _
    unfold one
    by_cases xx : x=i
    · subst i;simp [Ne.symm xy,Ne.symm xz,Ne.symm xw,a]
    by_cases yy : y=i
    · subst i;simp [xy,Ne.symm yz,Ne.symm yw,b]
    by_cases zz : z=i
    · subst i;simp [xz,yz,Ne.symm zw,c]
    by_cases ww : w=i
    · subst i;simp [xw,yw,zw,e]
    simp [xx,yy,zz,ww]
  have u := Tally.mono le
  rw [Tally.add,Tally.add,Tally.add,Tally.unit _ hx,Tally.unit _ hy,
    Tally.unit _ hz,Tally.unit _ hw] at u
  exact u

theorem allPaid (ok : correct n r L) (full : load n L q=6)
    (k : degree n L q=3) (hx : x<n) (hy : y<n) (ne : x≠y)
    (mx : mark L q x=1) (my : mark L q y=1) : pay n L q x y=1 := by
  have diff : L.start≠q := by
    intro eq;subst q
    have := origin ok;omega
  simp [load,one,diff] at full
  have capEq := capSize n L q
  simp [k] at capEq
  have eq := sPoint (n:=n) (a:=pay n L q) (b:=cap n L q)
    (fun _ i _ j => compatible ok i j) (full.trans capEq.symm) x hx y hy
  rw [eq]
  simp [cap,k,pair,ne,mx,my]

theorem remaining (ok : correct n r L) (hx : x<n) (hy : y<n)
    (view : matchList n L q [z,y,x]) (paid : pay n L q x y=1) : led n r L q z := by
  unfold pay at paid
  split at paid
  · omega
  split at paid
  · contradiction
  split at paid
  · rename_i h
    obtain ⟨i,hi,ix,iy,e⟩ := see.mp h.2
    have report := triple ok hx hy hi ix iy h.1
    rw [e] at report
    have eq : i=z := by
      have t := (view i hi).mp ((report i hi).mpr (by simp))
      simpa [ix,iy] using t
    subst i
    have v := valid_cons hi (valid_cons hy (head_valid hx))
    exact ⟨[z,y,x],v,⟨pair_safe _ _ _,allowedNew _ (by simp [ix,iy])⟩,rfl,e,
      fun u hu => (view _ (v _ hu)).mpr hu⟩
  · contradiction

theorem carry (ok : correct n r L) (witness : led n r L q x) (hw : w<n)
    (fresh : mark L q w=0) :
    mark L (L.next q w) x=1 ∧ mark L (L.next q w) w=1 := by
  obtain ⟨l,v,g,head,e,seen⟩ := witness
  subst q
  have notIn : w∉l := fun bad => by have := seen w bad;omega
  have go := allowedNew r notIn
  exact ⟨push ok v g hw go head,
    (canTell ok (valid_cons hw v) ⟨g,go⟩ hw (newest _ _ _)).mpr (by simp)⟩

-- A full allotment on a triple forces a witness for every possible
-- newest ID in it. A fourth fresh ID then requires a four-name state.
theorem noJoin (ok : correct n r L) (fit : bounded n m L) (size : 4≤n)
    (full : ∀ i, i<m → load n L i=6) (hx : x<n) (hy : y<n) (ne : x≠y) :
    ¬joined L x y := by
  intro mer
  obtain ⟨deg,mx,my⟩ := twoView (pairView ok hx hy) hx hy ne
  obtain ⟨z,hz,out⟩ := outside (L:=L) (q:=starts L x y) (n:=n) (by omega)
  have zx : z≠x := by intro e;subst z;omega
  have zy : z≠y := by intro e;subst z;omega
  let v := L.next (starts L x y) z
  have bound : v<m := fit.2 _ _ (pairFit fit hx hy) hz
  have view : matchList n L v [z,y,x] := triple ok hx hy hz zx zy mer
  obtain ⟨k,u,t,s⟩ := threeView view hx hy hz ne zx zy
  have endZ := remaining ok hx hy view (allPaid ok (full _ bound) k hx hy ne u t)
  have left : matchList n L v [x,z,y] := by
    intro i hi;rw [view _ hi];simp only [List.mem_cons];grind
  have right : matchList n L v [y,x,z] := by
    intro i hi;rw [view _ hi];simp only [List.mem_cons];grind
  have endX := remaining ok hy hz left (allPaid ok (full _ bound) k hy hz (Ne.symm zy) t s)
  have endY := remaining ok hz hx right (allPaid ok (full _ bound) k hz hx zx s u)
  obtain ⟨w,hw,no⟩ := outside (n:=n) (L:=L) (q:=v) (by omega)
  have xw : x≠w := by intro e;subst x;omega
  have yw : y≠w := by intro e;subst y;omega
  have zw : z≠w := by intro e;subst z;omega
  have a := carry ok endX hw no
  have b := carry ok endY hw no
  have c := carry ok endZ hw no
  have big := large hx hy hz hw ne (Ne.symm zx) xw (Ne.symm zy) yw zw a.1 b.1 c.1 a.2
  have free := (loadMax ok _).2 big
  have spent := full _ (fit.2 v w bound hw)
  omega

theorem bound (ok : correct n r L) (_fit : bounded n m L) :
    sum m (load n L)≤6*m := by
  have le := Tally.mono (n:=m) (g:=fun _ => 6) (f:=load n L)
    (fun i _ => (loadMax ok i).1)
  rwa [constant] at le

theorem paidUp (ok : correct n r L) (eq : sum m (load n L)=6*m) :
    ∀ i, i<m → load n L i=6 :=
  point (g:=fun _ => 6) (fun i _ => (loadMax ok i).1) (eq.trans (constant m 6).symm)

def price (n : Nat) := if n≤4 then 2^n else 1+n*n

theorem arithmetic (ok : correct n r L) (fit : bounded n m L) (large : 5≤n) :
    6*(1+n*n) ≤ sum m (load n L) := by
  have p := bill ok fit 6 (fun _ _ _ _ _ _ => by omega) (by decide)
  rw [show n*(n-1)=n*n-n by rw [Nat.mul_sub,Nat.mul_one]] at p
  have ge := Nat.mul_le_mul_left n (show 1≤n by omega)
  rw [Nat.mul_one] at ge
  omega

theorem lower (ok : correct n r L) (fit : bounded n m L) : price n≤m := by
  have total := bound ok fit
  by_cases plenty : 5≤n
  · have := arithmetic ok fit plenty
    simp [price,show ¬n≤4 by omega];omega
  have lo := bill ok fit (n+1) (fun _ _ _ _ _ _ => Nat.le_refl _) (by omega)
  have visits : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
  rcases visits with rfl|rfl|rfl|rfl|rfl
  · change 1≤m;omega
  · change 2≤m;omega
  · change 4≤m;omega
  · change 8≤m;omega
  · change 16≤m
    by_cases enough : 16≤m
    · exact enough
    have sat := paidUp ok (show sum m (load 4 L)=6*m by omega)
    have p := bill ok fit 6 (fun _ i _ j u h =>
      False.elim (noJoin ok fit (by decide) sat i j u h)) (by decide)
    omega

theorem optimal (ok : correct n r L) (fit : bounded n (1+n*n) L) (large : 5≤n) :
    ∀ i, i<n → ∀ j, j<n → i≠j → ¬joined L i j := by
  have sat := paidUp ok (Nat.le_antisymm (bound ok fit) (arithmetic ok fit large))
  exact fun _ hi _ hj ne => noJoin ok fit (by omega) sat hi hj ne
end Trust
