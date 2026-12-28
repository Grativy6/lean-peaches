import Routing
namespace Parcel
open RunNames

abbrev Panel := Nat → Nat → Bool
def allPanels (p : Panel → Prop) := ∀ f,p f
def somePanel (p : Panel → Prop) := ∃ f,p f
def recorded {T : Type} (P Q : List T → Prop) (m n : Nat) (f : Panel) :=
  ∀ t, t<n → ∃ xs : List T, xs.length=m ∧ ∀ i, (f t i=true ↔ success P Q xs i)
def distinguishes (m a b n : Nat) (f : Panel) :=
  ∀ i j, Band m a b i → j≤m → i≠j → ∃ t, t<n ∧ f t i≠f t j
def passesPanel (m n : Nat) (f : Panel) (tag : Nat → Nat) :=
  ∀ i j, i≤m → j≤m → tag i=tag j → ∀ t, t<n → f t i=f t j
def enough (m a b n : Nat) := Stretch m a b = 0 ∨ Spaces m a b ≤ n+n
def slide (m a b n : Nat) : Panel :=
  fun t i => decide (a+t ≤ i ∧ i+b ≤ m ∧ i < a+t+n)

def ChallengeLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allN (fun n => allPanels (fun f =>
  implies (recorded P Q m n f) (implies (distinguishes m a b n f)
    (allMap (fun tag => iffP (passesPanel m n f tag) (knows P Q m tag))))))))

def FloorLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allN (fun n => allPanels (fun f =>
  implies (recorded P Q m n f) (implies (distinguishes m a b n f)
     (implies (ltN zero (Stretch m a b)) (leN (Spaces m a b) (plusC n n))))))))

def SlideLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allN (fun n =>
  implies (enough m a b n)
    (both (recorded P Q m n (slide m a b n)) (distinguishes m a b n (slide m a b n))))))

def PanelLaw : Prop :=
allProblems (fun _ P Q a b => allN (fun m => allN (fun n =>
  iffP (somePanel (fun f => both (recorded P Q m n f) (distinguishes m a b n f)))
       (enough m a b n))))

theorem challenge_law : ChallengeLaw := by
  intro T P Q a b p q m n f actual separate tag
  constructor
  · intro accepted
    apply (tag_law _ _ _ _ _ p q _ _).mpr
    intro i j here inRange same
    change i=j
    by_cases eq : i=j
    · exact eq
    · obtain ⟨t,l,diff⟩ := separate i j here inRange eq
      have u : i+b≤m := here.2
      exact (diff (accepted i j (by omega) inRange same t l)).elim
  · rintro ⟨g,read⟩ i j u v same t l
    obtain ⟨xs,len,view⟩ := actual t l
    have e : f t i=true ↔ f t j=true :=
      (view i).trans ((read xs len i u).symm.trans (by rw [same]; exact (read xs len j v).trans (view j).symm))
    cases x : f t i <;> cases y : f t j <;> simp_all only [Bool.false_eq_true,iff_false,not_true_eq_false]

theorem select_each (r : Nat) (p : Nat → Nat → Prop)
    (h : ∀ j,j<r → ∃ x,p j x) : ∃ f : Nat → Nat, ∀ j,j<r → p j (f j) := by
  induction r with
  | zero => exact ⟨id,fun _ u => (Nat.not_lt_zero _ u).elim⟩
  | succ r ih =>
    obtain ⟨g,a⟩ := ih (fun j e => h j (Nat.lt_succ_of_lt e))
    obtain ⟨x,b⟩ := h r (Nat.lt_succ_self r)
    refine ⟨fun k => if k=r then x else g k,?_⟩
    intro k hk
    by_cases eq : k=r
    · subst k;simpa using b
    · simpa [eq] using a k (by omega)

theorem turn {T : Type} {P Q : List T → Prop} {a b m n : Nat}
    (p : Price P a) (q : Price Q b) {f : Panel} (actual : recorded P Q m n f)
    (t : Nat) (l : t<n) (x y : Nat) (order : x<y)
    (s : f t x≠f t (x+1)) (r : f t y≠f t (y+1)) : f t x≠f t y := by
  intro same
  obtain ⟨xs,_,view⟩ := actual t l
  have convex (i j k : Nat) (u : i≤k) (v : k≤j)
      (g : f t i=true) (h : f t j=true) : f t k=true :=
    (view k).mpr (between_law _ _ _ _ _ p q xs i j k ((view i).mp g) ((view j).mp h) ⟨u,v⟩)
  cases val : f t x
  · have hi : f t (x+1)=true := by cases e : f t (x+1) <;> first | rfl | exact (s (val.trans e.symm)).elim
    have z : f t (y+1)=true := by cases e : f t (y+1) <;> first | rfl | exact (r (same.symm.trans (val.trans e.symm))).elim
    exact r ((convex _ _ _ order (Nat.le_succ y) hi z).trans z.symm)
  · have z := same.symm.trans val
    exact s (val.trans (convex _ _ _ (Nat.le_succ x) order val z).symm)

def touch (a i : Nat) := a-1+i
def edgeCode (t : Nat) (v : Bool) := t+t+(if v then 1 else 0)
theorem edge_diff {x y : Nat} {u v : Bool} (e : edgeCode x u = edgeCode y v) :
    x=y ∧ u=v := by
  unfold edgeCode at e
  cases u <;> cases v <;> simp at * <;> omega

theorem floor_law : FloorLaw := by
  intro T P Q a b p q m n f actual sep active
  have pos := p.1
  have last := q.1
  change 0<m+1-(a+b) at active
  have test : ∀ i, i<Spaces m a b → ∃ t, t<n ∧ f t (touch a i)≠f t (touch a i+1) := by
    intro i l
    change i<1+(m+1-(a+b)) at l
    unfold touch
    by_cases e : i=0
    · subst i
      obtain ⟨t,ok,diff⟩ := sep (a-1+0+1) (a-1+0)
        (by unfold Band both leN plusC;omega) (by omega) (by omega)
      exact ⟨t,ok,Ne.symm diff⟩
    · apply sep
      · unfold Band both leN plusC;omega
      · omega
      · omega
  obtain ⟨which,choice⟩ := select_each (Spaces m a b)
    (fun i t => t<n ∧ f t (touch a i)≠f t (touch a i+1)) test
  apply (capacity_law _ _).mp
  refine ⟨fun i => edgeCode (which i) (f (which i) (touch a i)),?_,(label_law _ _).mpr ?_⟩
  · intro i h
    have l := (choice i h).1
    unfold edgeCode ltN plusC; dsimp only; split <;> omega
  · intro i j hi hj same
    obtain ⟨eq,e⟩ := edge_diff same
    obtain ⟨l,x⟩ := choice i hi
    have y := (choice j hj).2
    rw [←eq] at e y
    have low : ¬i<j := fun h => turn p q actual _ l _ _ (by unfold touch;omega) x y e
    have high : ¬j<i := fun h => turn p q actual _ l _ _ (by unfold touch;omega) y x e.symm
    unfold eqN;omega

theorem slide_real {T : Type} {P Q : List T → Prop} {a b : Nat}
    (p : Price P a) (q : Price Q b) (m n : Nat) : recorded P Q m n (slide m a b n) := by
  intro t l
  by_cases e : a+t+b≤m
  · obtain ⟨xs,len,res⟩ := window p q m (a+t) (min (m-b) (a+t+n-1))
      (by omega) (by omega) (by omega)
    refine ⟨xs,len,?_⟩
    intro i;rw [res];simp only [slide,decide_eq_true_eq];omega
  · obtain ⟨xs,len,no⟩ := blank_law _ _ _ _ _ p q m
    refine ⟨xs,len,?_⟩
    intro i;constructor
    · intro h;simp only [slide,decide_eq_true_eq] at h;omega
    · intro h;exact (no i h).elim

theorem slide_separates (a b m n : Nat) (h : enough m a b n) :
    distinguishes m a b n (slide m a b n) := by
  have earlier (i j : Nat) (li : a ≤ i) (u : j+b ≤ m) (l : i < j) :
      ∃ t, t<n ∧ slide m a b n t i ≠ slide m a b n t j := by
    unfold enough Stretch Spaces plusC minusC one at h
    by_cases e : j<a+n
    · refine ⟨j-a,by omega,?_⟩
      have x : slide m a b n (j-a) i=false := decide_eq_false (by omega)
      have y : slide m a b n (j-a) j=true := decide_eq_true (by omega)
      rw [x,y];decide
    · refine ⟨i+1-(a+n),by omega,?_⟩
      have x : slide m a b n (i+1-(a+n)) i=true := decide_eq_true (by omega)
      have y : slide m a b n (i+1-(a+n)) j=false := decide_eq_false (by omega)
      rw [x,y];decide
  intro i j hi _ diff
  change a≤i ∧ i+b≤m at hi
  by_cases e : a≤j ∧ j+b≤m
  · by_cases small : i<j
    · exact earlier i j hi.1 e.2 small
    · obtain ⟨t,l,d⟩ := earlier j i e.1 hi.2 (by omega)
      exact ⟨t,l,Ne.symm d⟩
  · unfold enough Stretch Spaces plusC minusC one at h
    refine ⟨i+1-(a+n),by omega,?_⟩
    have x : slide m a b n (i+1-(a+n)) i=true := decide_eq_true (by omega)
    have y : slide m a b n (i+1-(a+n)) j=false := decide_eq_false (by omega)
    rw [x,y];decide

theorem slide_law : SlideLaw :=
  fun _ _ _ _ _ p q m n h => ⟨slide_real p q m n,slide_separates _ _ _ _ h⟩

theorem panel_law : PanelLaw := by
  intro T P Q a b p q m n
  constructor
  · rintro ⟨f,record,sep⟩
    by_cases e : Stretch m a b=0
    · exact Or.inl e
    · exact Or.inr (floor_law _ _ _ _ _ p q m n f record sep (Nat.pos_of_ne_zero e))
  · intro h
    exact ⟨slide m a b n,slide_law _ _ _ _ _ p q m n h⟩
end Parcel
