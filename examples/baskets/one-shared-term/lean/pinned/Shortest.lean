import LineItems

/-! Review the claimed minimum by checking a proof of both bounds.
    A branch starts with a live quote and accounts for every line it misses. -/
namespace Shortest
open RunNames LineItems

abbrev Pool := Nat → Bool
def allPool (p : Pool → Prop) := ∀ a,p a
def subtract (x y : Nat) := x-y

def minusOne : Nat → Nat :=
fun x => subtract x one

def Start : Pool :=
fun _ => lit

def Available : Nat → Pool → Nat → Prop :=
fun m p i => both (ltN i m) (eqB (p i) lit)

def After : Menu → Pool → Nat → Pool :=
fun d p x i => andB (p i) (notB (d i x))

def Safe : Nat → Nat → Nat → Menu → Pool → Prop :=
fun t m k d p => allMap (fun w => someN (fun i =>
  both (Available m p i) (FitsView t k d w i)))

def Branch : Nat → Nat → Nat → Menu → Pool → Nat → Prop :=
fun t m k d p i => both (Available m p i)
  (allN (fun x => implies (ltN x t) (implies (Miss d i x)
    (Safe t m k d (After d p x)))))

def Prepend : Nat → View → View :=
fun x w a => choose (sameN a zero) x (w (minusOne a))

def Delete : Nat → View → Nat → View :=
fun k w j a => w (Omit k j a)

def Minimum : Nat → Nat → Nat → Menu → View → Prop :=
fun t m k d w => both (Exposes t m k d w)
  (allN (fun q => allMap (fun v => implies (Exposes t m q d v) (leN k q))))

def Essential : Nat → Nat → Nat → Menu → View → Prop :=
fun t m k d w => both (Exposes t m k d w)
  (allN (fun j => implies (ltN j k) (deny (Exposes t m (minusOne k) d (Delete (minusOne k) w j)))))

def TwoQuotes : Menu :=
fun i x => orB (sameN x zero) (sameN x (successor i))

def Long : View :=
fun j => successor j

def Brief : View :=
fun _ => zero

def AfterLaw : Prop :=
allN (fun m => allMenu (fun d => allPool (fun p => allN (fun i => allN (fun x =>
  iffP (Available m (After d p x) i)
    (both (Available m p i) (eqB (d i x) off)))))))

def StartLaw : Prop :=
allN (fun t => allN (fun m => allN (fun k => allMenu (fun d =>
  iffP (Safe t m k d Start) (Passes t m k d)))))

def BaseLaw : Prop :=
allN (fun t => allN (fun m => allMenu (fun d => allPool (fun p =>
  iffP (Safe t m zero d p) (someN (Available m p))))))

def SpendLaw : Prop :=
allN (fun t => allN (fun m => allN (fun k => allMenu (fun d => allPool (fun p => allN (fun x =>
  implies (ltN x t) (implies (Safe t m (successor k) d p) (Safe t m k d (After d p x)))))))))

def RestoreLaw : Prop :=
allN (fun t => allN (fun k => allMenu (fun d => allMap (fun w => allN (fun a => allN (fun j =>
  implies (ltN a (successor k)) (implies (eqB (d j (w a)) off)
    (implies (FitsView t k d (Delete k w a) j) (FitsView t (successor k) d w j)))))))))

def StepLaw : Prop :=
allN (fun t => allN (fun m => allN (fun k => allMenu (fun d => allPool (fun p => allN (fun i =>
  implies (Available m p i)
    (iffP (Safe t m (successor k) d p) (Branch t m k d p i))))))))

def ChoiceLaw : Prop :=
allN (fun t => allN (fun m => allN (fun k => allMenu (fun d => allPool (fun p =>
  iffP (Safe t m (successor k) d p) (someN (Branch t m k d p)))))))

def ShorterLaw : Prop :=
allN (fun t => allN (fun m => allN (fun k => allMenu (fun d => allN (fun q =>
  implies (leN q k) (implies (Passes t m k d) (Passes t m q d)))))))

def PositiveLaw : Prop :=
allN (fun t => allN (fun m => allN (fun k => allMenu (fun d => allMap (fun w =>
  iffP (Minimum t m (successor k) d w)
    (both (Exposes t m (successor k) d w) (Safe t m k d Start)))))))

def EmptyLaw : Prop :=
allN (fun t => allN (fun m => allMenu (fun d => allMap (fun w =>
  iffP (Minimum t m zero d w) (eqN m zero)))))

def NecessaryLaw : Prop :=
allN (fun t => allN (fun m => allN (fun k => allMenu (fun d => allMap (fun w =>
  implies (Minimum t m k d w) (Essential t m k d w))))))

def UniqueLaw : Prop :=
allN (fun t => allN (fun m => allN (fun k => allN (fun q => allMenu (fun d =>
  allMap (fun w => allMap (fun v => implies (Minimum t m k d w)
    (implies (Minimum t m q d v) (eqN k q)))))))))

def ControlLaw : Prop :=
both (Essential three two two TwoQuotes Long)
  (both (Minimum three two one TwoQuotes Brief) (deny (Minimum three two two TwoQuotes Long)))

theorem after_law : AfterLaw := by
  intro m d p i x
  change (i<m ∧ (p i && !d i x)=true) ↔ (i<m ∧ p i=true) ∧ d i x=false
  cases p i <;> cases d i x <;> simp

theorem start_law : StartLaw := by
  intro t m k d
  constructor
  · intro h w
    obtain ⟨i,live,y⟩ := h w
    exact ⟨i,live.1,y⟩
  · intro h w
    obtain ⟨i,hi,y⟩ := h w
    exact ⟨i,⟨hi,rfl⟩,y⟩

theorem base_law : BaseLaw := by
  intro t m d p
  constructor
  · intro h
    obtain ⟨i,z,_⟩ := h id
    exact ⟨i,z⟩
  · rintro ⟨i,z⟩ _
    exact ⟨i,z,fun _ e => (Nat.not_lt_zero _ e).elim⟩

theorem spend_law : SpendLaw := by
  intro t m k d p x hx cover w
  obtain ⟨i,hi,u⟩ := cover (Prepend x w)
  have h : Prepend x w 0=x := rfl
  have first := u 0 (show 0<k+1 by omega) (h.symm ▸ hx)
  rw [h] at first
  refine ⟨i,(after_law m d p i x).mpr ⟨hi,first⟩,?_⟩
  intro a ha hv
  have e : Prepend x w (a+1)=w a := by
    simp [Prepend,choose,sameN,zero,minusOne,subtract,one]
  have z := u (a+1) (Nat.succ_lt_succ ha) (e.symm ▸ hv)
  rw [e] at z
  exact z

theorem restore_law : RestoreLaw := by
  intro t k d w a j ha first tail b hb line
  change a<k+1 at ha
  change b<k+1 at hb
  by_cases e : b=a
  · subst b;exact first
  have reach : ∃ c,c<k ∧ Delete k w a c=w b := by
    by_cases u : b=k
    · exact ⟨a,by omega,by simp [Delete,Omit,choose,sameN,u]⟩
    · exact ⟨b,by omega,by simp [Delete,Omit,choose,sameN,e]⟩
  obtain ⟨c,hc,p⟩ := reach
  have z := tail c hc (p.symm ▸ line)
  rw [p] at z
  exact z

theorem step_law : StepLaw := by
  intro t m k d p i hi
  constructor
  · intro h
    exact ⟨hi,fun x hx _ => spend_law t m k d p x hx h⟩
  · rintro ⟨_,branches⟩ w
    by_cases a : Hit t (successor k) d w i
    · obtain ⟨j,hj,lt,u⟩ := a
      obtain ⟨r,live,z⟩ := branches _ lt u (Delete k w j)
      have e := (after_law _ _ _ _ _).mp live
      exact ⟨r,e.1,restore_law _ _ _ _ _ _ hj e.2 z⟩
    · refine ⟨i,hi,?_⟩
      intro y hy lt
      cases e : d i (w y)
      · rfl
      · exact (a ⟨y,hy,lt,e⟩).elim

theorem choice_law : ChoiceLaw := by
  intro t m k d p
  constructor
  · intro h
    obtain ⟨i,hi,_⟩ := h id
    exact ⟨i,(step_law _ _ _ _ _ i hi).mp h⟩
  · rintro ⟨i,b⟩
    exact (step_law _ _ _ _ _ _ b.1).mpr b

theorem shorter_law : ShorterLaw := by
  intro t m k d q h a w
  obtain ⟨i,u,v⟩ := a w
  exact ⟨i,u,fun j hj => v j (Nat.lt_of_lt_of_le hj h)⟩

theorem positive_law : PositiveLaw := by
  intro t m k d w
  constructor
  · rintro ⟨e,lower⟩
    refine ⟨e,(start_law _ _ _ _).mpr ?_⟩
    intro v
    apply Classical.byContradiction
    intro absent
    exact Nat.not_succ_le_self k (lower k v ((view_law _ _ _ _ _).mp absent))
  · rintro ⟨e,tree⟩
    refine ⟨e,?_⟩
    intro q v kill
    by_cases h : q≤k
    · have pass := shorter_law t m k d q h ((start_law _ _ _ _).mp tree)
      exact ((view_law _ _ _ _ _).mpr kill (pass v)).elim
    · change k+1≤q
      omega

theorem empty_law : EmptyLaw := by
  intro t m d w
  constructor
  · rintro ⟨e,_⟩
    by_cases h : 0<m
    · obtain ⟨a,ha,_⟩ := e 0 h
      exact (Nat.not_lt_zero _ ha).elim
    · change m=0
      omega
  · intro e
    change m=0 at e
    subst m
    exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim,fun q _ _ => Nat.zero_le q⟩

theorem necessary_law : NecessaryLaw := by
  rintro t m k d w ⟨e,b⟩
  refine ⟨e,?_⟩
  intro j h x
  have a : k≤k-1 := b _ _ x
  change j<k at h
  omega

theorem unique_law : UniqueLaw := by
  rintro t m k q d w v ⟨e,a⟩ ⟨h,b⟩
  exact Nat.le_antisymm (a _ _ h) (b _ _ e)

theorem control_law : ControlLaw := by
  have long : Essential three two two TwoQuotes Long := by
    constructor
    · intro i hi
      change i<2 at hi
      have f : i=0 ∨ i=1 := by omega
      rcases f with rfl|rfl
      · exact ⟨0,show 0<2 by decide,show 1<3 by decide,rfl⟩
      · exact ⟨1,show 1<2 by decide,show 2<3 by decide,rfl⟩
    · intro j hj e
      obtain ⟨a,ha,_,hit⟩ := e j hj
      have u : a=0 := by change a<1 at ha;omega
      subst a
      change j<2 at hj
      have v : j=0 ∨ j=1 := by omega
      rcases v with rfl|rfl <;> exact Bool.noConfusion (show false=true from hit)
  have best : Minimum three two one TwoQuotes Brief := by
    apply (positive_law three two 0 _ _).mpr
    refine ⟨?_,(base_law _ _ _ _).mpr ⟨0,show 0<2 by decide,rfl⟩⟩
    intro i _
    exact ⟨0,show 0<1 by decide,show 0<3 by decide,rfl⟩
  exact ⟨long,best,fun falseMin => (show 2≠1 by decide)
    (show 2=1 from unique_law _ _ _ _ _ _ _ falseMin best)⟩

end Shortest
