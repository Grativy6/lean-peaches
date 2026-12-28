import Omissions
namespace Calls
open RunNames Parcel OneStep Retired

def eight := 8
def outside (i : Nat) := i ≤ 42 ∧ (i<15 ∨ 27<i)
def coversBand (n : Nat) (f : Panel) (u : Nat) :=
  u<n ∧ ∀ i, 15≤i → i≤27 → f u i=true

def CeilingLaw : Prop :=
allN (fun n => allPanels (fun f => allPanels (fun q =>
    implies (recorded reserve reserve fortyTwo n f) (implies (Detect fortyTwo fifteen fifteen n f q)
      (leN seven n)))))

def OutsideLaw : Prop :=
allN (fun n => allPanels (fun f => allPanels (fun q => allN (fun i =>
    implies (recorded reserve reserve fortyTwo n f) (implies (Detect fortyTwo fifteen fifteen n f q)
      (implies (outside i) (leN one (cost n q i))))))))

def FullLaw : Prop :=
allN (fun n => allPanels (fun f => allPanels (fun q => allN (fun u =>
    implies (recorded reserve reserve fortyTwo n f) (implies (Detect fortyTwo fifteen fifteen n f q)
      (implies (coversBand n f u) (leN eight n)))))))

def SecondLaw : Prop :=
allN (fun n => allPanels (fun f => allPanels (fun q => allN (fun i =>
    implies (recorded reserve reserve fortyTwo n f) (implies (Detect fortyTwo fifteen fifteen n f q)
      (implies (leN n seven) (implies (outside i) (leN two (cost n q i)))))))))

theorem ceiling_law : CeilingLaw := by
  intro n f q actual sep
  have l : 14 ≤ n+n :=
    query_law _ _ _ _ _ fixed_law fixed_law 42 n f q actual sep (show 0<13 by decide)
  change 7≤n;omega

theorem used (n : Nat) (v : Seen) (i : Nat) (l : i<n) (h : v i=true) :
    1≤paid n v := by
  induction n generalizing v i with
  | zero => omega
  | succ n ih =>
    rw [paid]
    cases i with
    | zero => simp [h]
    | succ i =>
      have x := ih (tail v) i (Nat.lt_of_succ_lt_succ l) h
      omega

theorem only_once (n : Nat) (v : Seen) (i j : Nat) (l : i<n) (h : j<n)
    (x : v i=true) (y : v j=true) (cheap : paid n v ≤1) : i=j := by
  induction n generalizing v i j with
  | zero => omega
  | succ n ih =>
    rw [paid] at cheap
    cases i <;> cases j
    · rfl
    · rename_i j
      have t := used n (tail v) j (Nat.lt_of_succ_lt_succ h) y
      simp [x] at cheap;omega
    · rename_i i
      have t := used n (tail v) i (Nat.lt_of_succ_lt_succ l) x
      simp [y] at cheap;omega
    · exact congrArg Nat.succ (ih (tail v) _ _ (Nat.lt_of_succ_lt_succ l) (Nat.lt_of_succ_lt_succ h)
        x y (by omega))

theorem outside_law : OutsideLaw := by
  intro n f q i _ sep ex
  obtain ⟨t,l,_,y,_⟩ := sep 15 i ⟨Nat.le_refl _,show 15+15≤42 by decide⟩ ex.1
    (show 15≠i by unfold outside at ex;omega)
  exact used n _ _ l y

theorem silent {n : Nat} {f : Panel} (actual : recorded reserve reserve 42 n f)
    (u : Nat) (l : u<n) (i : Nat) (ex : outside i) : f u i=false := by
  obtain ⟨xs,len,ok⟩ := actual u l
  cases e : f u i
  · rfl
  · have gap : 15≤i ∧ i+15≤xs.length :=
      space_law _ _ _ _ _ fixed_law fixed_law xs i ((ok i).mp e)
    unfold outside at ex;omega

theorem full_law : FullLaw := by
  rintro n f q u actual sep ⟨l,all⟩
  have diff := fullMask sep
  obtain ⟨z,lim,other⟩ := diff 15 27 ⟨Nat.le_refl _,show 15+15≤42 by decide⟩
    (show 27≤42 by decide) (by decide)
  have ne : z≠u := by
    intro e;subst z;exact other ((all 15 (Nat.le_refl _) (by decide)).trans (all 27 (by decide) (Nat.le_refl _)).symm)
  obtain ⟨endpt,edge,extra⟩ : ∃ e, (e=14 ∨ e=27) ∧ f z e≠f z (e+1) := by
    cases h : f z 15
    · exact ⟨27,Or.inr rfl,fun eq => other (h.trans ((eq.trans (silent actual z lim 28 (by unfold outside;omega))).symm))⟩
    · exact ⟨14,Or.inl rfl,fun eq => Bool.false_ne_true
        ((silent actual z lim 14 (by unfold outside;omega)).symm.trans (eq.trans h))⟩
  let point := fun i : Nat => if i=14 then endpt else 14+i
  let condition := fun i t => t<n ∧ f t (point i)≠f t (point i+1) ∧
    (i=14 → t=z) ∧ (i=0 ∨ i=13 → t=u)
  have each : ∀ i,i<15 → ∃ t,condition i t := by
    intro i hi
    by_cases last : i=14
    · subst i;exact ⟨z,lim,extra,fun _ => rfl,by omega⟩
    have pi : point i=14+i := ite_eq_right last
    by_cases e : i=0 ∨ i=13
    · refine ⟨u,l,?_,by omega,fun _ => rfl⟩
      rw [pi]
      rcases e with h|h
      · subst i
        rw [show 14+0+1=15 by rfl,silent actual u l 14 (by unfold outside;omega),all 15 (by decide) (by decide)]
        decide
      · subst i
        rw [show 14+13=27 by rfl,all 27 (by decide) (by decide),silent actual u l 28 (by unfold outside;omega)]
        decide
    · obtain ⟨t,a,b⟩ := diff (14+i) (14+i+1)
        (show 15≤14+i ∧ 14+i+15≤42 by omega) (show 14+i+1≤42 by omega) (by omega)
      exact ⟨t,a,by rw [pi];exact b,by omega,by omega⟩
  obtain ⟨pick,good⟩ := select_each 15 condition each
  have need : 15≤n+n := by
    apply (capacity_law 15 (n+n)).mp
    refine ⟨fun i => edgeCode (pick i) (f (pick i) (point i)),?_,(label_law _ _).mpr ?_⟩
    · intro i hi
      have bound := (good i hi).1
      unfold ltN edgeCode;dsimp only;split <;> omega
    · intro i j x y same
      obtain ⟨eq,bit⟩ := edge_diff same
      obtain ⟨a,m,extraI,endI⟩ := good i x
      obtain ⟨_,k,extraJ,endJ⟩ := good j y
      rw [←eq] at bit k extraJ endJ
      have id : point i=point j := by
        rcases Nat.lt_trichotomy (point i) (point j) with h|h|h
        · exact (turn fixed_law fixed_law actual _ a _ _ h m k bit).elim
        · exact h
        · exact (turn fixed_law fixed_law actual _ a _ _ h k m bit.symm).elim
      change i<15 at x
      change j<15 at y
      unfold eqN;unfold point at id
      by_cases a1 : i=14 <;> by_cases a2 : j=14 <;>
        simp [a1,a2] at id <;> grind
  change 8≤n;omega

theorem second_law : SecondLaw := by
  intro n f q i actual sep few ex
  change n≤7 at few
  change 2≤cost n q i
  by_cases cheap : cost n q i≤1
  · obtain ⟨u,l,_,qi,_⟩ := sep 15 i ⟨Nat.le_refl _,show 15+15≤42 by decide⟩ ex.1
      (show 15≠i by unfold outside at ex;omega)
    have tall : 8≤n := full_law n f q u actual sep (by
      refine ⟨l,?_⟩
      intro j left right
      obtain ⟨t,k,_,ti,neq⟩ := sep j i (show 15≤j ∧ j+15≤42 by omega) ex.1
        (show j≠i by unfold outside at ex;omega)
      have id : t=u := only_once n (col q i) t u k l ti qi cheap
      subst t
      have off := silent actual u l i ex
      change f u j ≠ f u i at neq
      rw [off] at neq
      cases e : f u j
      · contradiction
      · rfl)
    omega
  · omega
end Calls
