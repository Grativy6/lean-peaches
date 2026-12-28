import Visibility
namespace Clock
variable {n w d : Nat} {a b : State}

def lawful (rank : Bool) (w : Nat) : List Nat → Prop
  | [] => True
  | x::t => lawful rank w t ∧ 0<run rank w t x

-- Above an occupied or expired position all the live ranks are present.
def dense (n w : Nat) (a : State) :=
  ∀ i, i<n → ∀ r, 0<r → r≤w → a i≤r → ∃ j, j<n ∧ a j=r

theorem fill {x : Nat} (hx : x<n) (full : dense n w a) :
    dense n w (step true w a x) := by
  intro i hi r low high le
  by_cases top : r=w
  · exact ⟨x,hx,by simp [step,top]⟩
  have ne : i≠x := by
    intro e;subst i;simp [step] at le;omega
  by_cases below : a x≤w ∧ r<a x
  · have limit : a i≤r := by
      simp only [step,ne,fade,true_and,↓reduceIte] at le
      split at le <;> first | omega | split at le <;> omega
    obtain ⟨j,hj,t⟩ := full i hi r low high limit
    have diff : j≠x := by intro e;subst j;omega
    exact ⟨j,hj,by simp [step,diff,fade,t,show r≠w+1 by omega,below.1,Nat.le_of_lt below.2]⟩
  · have old := slow (w:=w) (a:=a) ne
    obtain ⟨j,hj,t⟩ := full i hi (r+1) (by omega) (by omega) (by omega)
    have diff : j≠x := by intro e;subst j;omega
    refine ⟨j,hj,?_⟩
    simp only [step,diff,↓reduceIte,fade,t,true_and]
    split <;> first | omega | split <;> omega

theorem reached {h : List Nat} (vh : Warning.valid n h) (ok : lawful true w h) :
    proper n w (run true w h) ∧ dense n w (run true w h) := by
  induction h with
  | nil =>
    refine ⟨⟨fun _ _ => Nat.le_refl _,?_⟩,?_⟩
    · intro i j _ _ _ le
      change w+1≤w at le;omega
    · intro i _ r _ hi le
      change w+1≤r at le;omega
  | cons i t ih =>
    have hi := vh i (by simp)
    obtain ⟨p,f⟩ := ih (fun j mem => vh j (List.mem_cons_of_mem _ mem)) ok.1
    exact ⟨step_proper p hi ok.2,fill hi f⟩

-- If any expired ID exists, pick one representative per positive rank.
theorem representatives {z : Nat} (hz : z<n) (closed : a z=0) (full : dense n w a) :
    ∃ f : Nat → Nat, ∀ i, i<w → f i<n ∧ a (f i)=i+1 := by
  have point : ∀ i, ∃ j, i<w → j<n ∧ a j=i+1 := by
    intro i
    by_cases lt : i<w
    · obtain ⟨j,v,eq⟩ := full z hz (i+1) (by omega) lt (by omega)
      exact ⟨j,fun _ => ⟨v,eq⟩⟩
    · exact ⟨0,fun x => False.elim (lt x)⟩
  exact ⟨fun i => Classical.choose (point i),fun i => Classical.choose_spec (point i)⟩

theorem quiet (size : n≤w) (full : dense n w a) (i : Nat) (hi : i<n) : 0<a i := by
  by_cases active : 0<a i
  · exact active
  obtain ⟨f,v⟩ := representatives hi (by omega : a i=0) full
  let g := fun j => if j=w then i else f j
  have fit : ∀ j, j<w+1 → g j<n := by
    intro j hj
    by_cases eq : j=w
    · simp [g,eq,hi]
    · simp [g,eq,(v j (by omega)).1]
  have bound := Warning.pigeon (w+1) n g fit (by
    intro j k hj hk eq
    unfold g at eq
    by_cases ej : j=w
    · by_cases ek : k=w
      · omega
      · simp [ej,ek] at eq
        have := (v k (by omega)).2
        rw [←eq] at this;omega
    · have u := (v j (by omega)).2
      by_cases ek : k=w
      · simp [ej,ek] at eq;rw [eq] at u;omega
      · simp [ej,ek] at eq
        rw [eq] at u
        have := (v k (by omega)).2
        omega)
  omega

theorem liveRoom (more : w<n) (full : dense n w a) {x : Nat}
    (hx : x<n) (fresh : a x=w+1) : room n w a := by
  suffices ∃ g : Nat → Nat, (∀ j, j<w+1 → g j<n ∧ 0<a (g j)) ∧
      (∀ i j, i<w+1 → j<w+1 → g i=g j → i=j) by
    obtain ⟨g,inside,unique⟩ := this
    intro f fit
    have ok : ∀ j, j<w+1 → 0<f (g j) ∧ f (g j)≤w :=
      fun j hj => fit _ (inside _ hj).1 (inside _ hj).2
    apply Classical.byContradiction
    intro no
    have bound := Warning.pigeon (w+1) w (fun j => f (g j)-1)
      (by intro j hj;have := ok _ hj;omega) (by
        intro i j hi hj e
        apply unique _ _ hi hj
        apply Classical.byContradiction
        intro diff
        have u := ok i hi
        have v := ok j hj
        exact no ⟨g i,g j,(inside _ hi).1,(inside _ hj).1,(inside _ hi).2,(inside _ hj).2,
          by omega,diff⟩)
    omega
  by_cases has : ∃ z, z<n ∧ a z=0
  · obtain ⟨z,hz,closed⟩ := has
    obtain ⟨f,v⟩ := representatives hz closed full
    let g := fun j => if j=w then x else f j
    have points : ∀ i, i<w+1 → g i<n ∧ a (g i)=i+1 := by
      intro i hi
      by_cases eq : i=w
      · simp [g,eq,hx,fresh]
      · have := v i (by omega);simp [g,eq,this.1,this.2]
    refine ⟨g,fun i hi => ⟨(points _ hi).1,by have := (points _ hi).2;omega⟩,?_⟩
    intro i j hi hj e
    have t := (points _ hi).2
    rw [e] at t;have := (points _ hj).2;omega
  · refine ⟨fun i => i,?_,fun _ _ _ _ e => e⟩
    intro i hi
    have lt : i<n := by omega
    have ne : a i≠0 := fun e => has ⟨i,lt,e⟩
    exact ⟨lt,show 0<a i by omega⟩

def rankView (n w d : Nat) (a b : State) :=
  n≤w ∨ matchView n w d a b ∨
    ((∀ i, i<n → (0<a i ↔ 0<b i)) ∧ (∀ i, i<n → a i≤w) ∧ (∀ i, i<n → b i≤w))

theorem rankActual {h g : List Nat} (pw : 0<w) (vh : Warning.valid n h)
    (vg : Warning.valid n g) (hh : lawful true w h) (hg : lawful true w g) :
    agree n w true d (run true w h) (run true w g) ↔
      rankView n w d (run true w h) (run true w g) := by
  obtain ⟨pa,da⟩ := reached vh hh
  obtain ⟨pb,db⟩ := reached vg hg
  generalize run true w h = a at *
  generalize run true w g = b at *
  constructor
  · intro e
    by_cases enough : n≤w
    · exact Or.inl enough
    right
    cases d with
    | zero =>
      left
      exact ⟨fun _ _ => by simp,fun ⟨_,_,_,_,bad⟩ => False.elim (by omega)⟩
    | succ d =>
      by_cases many : room n w a
      · exact Or.inl (necessary pw pa pb many e)
      right
      refine ⟨fun i hi => (e i hi).1,?_,?_⟩
      · intro i hi
        have := pa.1 i hi
        have notNew : a i≠w+1 := fun u => many (liveRoom (by omega) da hi u)
        omega
      · intro i hi
        have := pb.1 i hi
        have notNew : b i≠w+1 := fun u => many (retainRoom
          (liveRoom (by omega) db hi u) (fun j hj => (e j hj).1.mpr))
        omega
  · rintro (small|v|⟨cl,ca,cb⟩)
    · suffices ∀ r, ∀ u z, dense n w u → dense n w z → agree n w true r u z from this d a b da db
      intro r
      induction r with
      | zero => exact fun _ _ _ _ => trivial
      | succ r ih =>
        intro u z x y i hi
        exact ⟨⟨fun _ => quiet small y i hi,fun _ => quiet small x i hi⟩,
          fun _ => ih _ _ (fill hi x) (fill hi y)⟩
    · exact sufficient pa.1 pb.1 v
    · exact saturated pw cl ca cb
end Clock
