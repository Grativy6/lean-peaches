import Weight
namespace Trust
open Warning Tally
variable {n m x y z q : Nat} {r : Bool} {L : Machine}
def ticket (L : Machine) (x y q z : Nat) :=
  if z=x ∨ z=y then 0 else one (L.next (starts L x y) z) q

theorem thirdUnique (ok : correct n r L) (hx : x<n) (hy : y<n)
    (mer : joined L x y) (hz : z<n) (zx : z≠x) (zy : z≠y)
    {v : Nat} (hv : v<n) (vx : v≠x) (vy : v≠y)
    (e : L.next (starts L x y) z=L.next (starts L x y) v) : z=v := by
  have t := triple ok hx hy hz zx zy mer
  rw [e] at t
  have hit := (t z hz).mpr (by simp)
  have := (triple ok hx hy hv vx vy mer z hz).mp hit
  simpa [zx,zy] using this

theorem payouts (ok : correct n r L) (hx : x<n) (hy : y<n) (ne : x≠y)
    (mer : joined L x y) (q : Nat) :
    pay n L q x y=3*one (starts L x y) q + sum n (ticket L x y q) := by
  have pairCost := (twoView (pairView ok hx hy) hx hy ne).1
  have same : starts L x y=starts L y x := mer
  by_cases hit : visit n L q x y=true
  · obtain ⟨z,hz,zx,zy,atQ⟩ := see.mp hit
    have p := (threeView (triple ok hx hy hz zx zy mer) hx hy hz ne zx zy).1
    rw [atQ] at p
    have diff : starts L x y≠q := by intro e;rw [e] at pairCost;omega
    have single : ∀ v, v<n → ticket L x y q v=one z v := by
      intro v hv
      unfold ticket one
      by_cases vz : v=z
      · subst v;simp [zx,zy,atQ]
      by_cases e : v=x ∨ v=y
      · simp [e,Ne.symm vz]
      have outside : L.next (starts L x y) v ≠ q := by
        intro bad
        exact vz (thirdUnique ok hx hy mer hv (fun a => e (Or.inl a))
          (fun a => e (Or.inr a)) hz zx zy (bad.trans atQ.symm))
      simp [outside,Ne.symm vz]
    rw [Tally.same single,Tally.unit _ hz]
    simp [pay,ne,←same,diff,hit,one]
  · have silent : ∀ v, v<n → ticket L x y q v=0 := by
      intro v hv
      unfold ticket one
      split
      · rfl
      · rename_i e
        split
        · rename_i bad
          exact False.elim (hit (see.mpr ⟨v,hv,fun a => e (Or.inl a),fun a => e (Or.inr a),bad⟩))
        · rfl
    rw [Tally.same silent,Tally.constant]
    by_cases e : starts L x y=q <;> simp [pay,ne,←same,e,hit,one]

theorem pairFit (fit : bounded n m L) (hx : x<n) (hy : y<n) : starts L x y<m :=
  fits_after fit (valid_cons hy (head_valid hx))

theorem totalPair (ok : correct n r L) (fit : bounded n m L)
    (hx : x<n) (hy : y<n) :
    sum m (fun q => pay n L q x y) =
    if x=y then 6 else if starts L x y=starts L y x then n+1 else 6 := by
  by_cases eq : x=y
  · subst y
    have e : ∀ q, q<m → pay n L q x x=6*one (after L [x]) q := by intro q _; simp [pay]
    rw [Tally.same e,Tally.mul,Tally.unit _ (fits_after fit (head_valid hx))]
    simp
  have left := pairFit fit hx hy
  have right := pairFit fit hy hx
  by_cases mer : starts L x y=starts L y x
  · have eqs : ∀ q, q<m → pay n L q x y=3*one (starts L x y) q + sum n (ticket L x y q) :=
      fun q _ => payouts ok hx hy eq mer q
    rw [Tally.same eqs,Tally.add,Tally.mul,Tally.unit _ left,Tally.commute]
    have targets : ∀ z, z<n →
        sum m (fun q => ticket L x y q z) + (one x z+one y z) = 1 := by
      intro z hz
      have bound := fit.2 _ _ left hz
      by_cases near : z=x ∨ z=y
      · have zero : ∀ q, q<m → ticket L x y q z=0 := fun q _ => by simp [ticket,near]
        rw [Tally.same zero,constant]
        unfold one;split <;> split <;> omega
      · have once : ∀ q, q<m → ticket L x y q z=one (L.next (starts L x y) z) q :=
          fun q _ => by simp [ticket,near]
        rw [Tally.same once,Tally.unit _ bound]
        unfold one;split <;> split <;> omega
    have count := Tally.same targets
    rw [Tally.add,Tally.add,Tally.unit _ hx,Tally.unit _ hy,Tally.constant] at count
    simp only [eq,mer,↓reduceIte];omega
  · have eqs : ∀ q, q<m →
        pay n L q x y=3*one (starts L x y) q + 3*one (starts L y x) q := by
      intro q _
      by_cases a : starts L x y=q
      · have b : starts L y x≠q := fun v => mer (a.trans v.symm)
        simp [pay,eq,a,b,one]
      · by_cases b : starts L y x=q <;> simp [pay,eq,mer,a,b,one]
    rw [Tally.same eqs,Tally.add,Tally.mul,Tally.mul,Tally.unit _ left,Tally.unit _ right]
    simp [eq,mer]

theorem bill (ok : correct n r L) (fit : bounded n m L) (k : Nat)
    (due : ∀ i, i<n → ∀ j, j<n → i≠j → joined L i j → k≤n+1)
    (small : k≤6) :
    6+6*n+k*(n*(n-1)) ≤ sum m (load n L) := by
  have fee : ∀ i, i<n → ∀ j, j<n → (if i=j then 6 else k) ≤ sum m (fun q => pay n L q i j) := by
    intro i hi j hj
    rw [totalPair ok fit hi hj]
    by_cases eq : i=j
    · simp [eq]
    · simp only [eq,↓reduceIte]
      split
      · exact due i hi j hj eq (by assumption)
      · exact small
  have all := Tally.sMono fee
  rw [offCost] at all
  unfold load
  rw [Tally.add,Tally.mul,Tally.unit _ fit.1,transfer]
  omega
end Trust
