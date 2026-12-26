import RunNames

/-! Slot i on desk d is the (i+1)-st local occurrence of a fixed wording.
    Eligibility counts all copies of that wording across the participating desks. -/
namespace Isolated
open RunNames

abbrev Policy := Nat → Nat → Nat
def allPolicy (p : Policy → Prop) := ∀ f, p f
def somePolicy (p : Policy → Prop) := ∃ f, p f
def either (p q : Prop) := p ∨ q
def mulN (x y : Nat) := x*y
def subN (x y : Nat) := x-y
def maxN (x y : Nat) := max x y
def half (r : Nat) := r/2
def spare (r : Nat) := r%2
def early (i h : Nat) := decide (i<h)
def nine := 9
def eight := 8
def ten := 10

def Cost : Nat → Nat → Nat :=
fun p r => choose (sameN p zero) zero
  (maxN r (addN (mulN (half r) p) (spare r)))

def Together : Nat → Nat → Nat → Nat → Nat → Prop :=
fun r d i e j => both (ltN i r) (both (ltN j r)
  (either (eqN d e) (leN (addN (successor i) (successor j)) r)))

def Scope : Nat → Nat → Nat → Policy → Prop :=
fun p r m f => allN (fun d => allN (fun i => implies (ltN d p)
  (implies (ltN i r) (ltN (f d i) m))))

def Sound : Nat → Nat → Policy → Prop :=
fun p r f => allN (fun d => allN (fun i => allN (fun e => allN (fun j =>
  implies (ltN d p) (implies (ltN e p) (implies (Together r d i e j)
    (implies (eqN (f d i) (f e j)) (both (eqN d e) (eqN i j)))))))))

def Possible : Nat → Nat → Nat → Prop :=
fun p r m => somePolicy (fun f => both (Scope p r m f) (Sound p r f))

def Next : Nat → Nat → Nat :=
fun p d => choose (sameN (successor d) p) zero (successor d)

def Pack : Nat → Nat → Nat → Nat :=
fun p i d => addN (mulN i p) d

def Mirror : Nat → Nat → Policy :=
fun p r d i => choose (early i (half r)) (Pack p i d)
  (choose (early i (addN (half r) (spare r))) (mulN (half r) p)
    (Pack p (subN r (successor i)) (Next p d)))

def Assign : Nat → Nat → Policy :=
fun p r d i => choose (sameN p one) i (Mirror p r d i)

def RotateLaw : Prop :=
allN (fun p => allN (fun d => allN (fun e => implies (leN two p)
  (implies (ltN d p) (implies (ltN e p)
    (both (both (ltN (Next p d) p) (neN (Next p d) d))
      (implies (eqN (Next p d) (Next p e)) (eqN d e))))))))

def LowerLaw : Prop :=
allN (fun p => allN (fun r => allN (fun m => implies (Possible p r m) (leN (Cost p r) m))))

def RangeLaw : Prop :=
allN (fun p => allN (fun r => Scope p r (Cost p r) (Assign p r)))

def FrontierLaw : Prop :=
allN (fun p => allN (fun r => allN (fun d => allN (fun i => allN (fun e => allN (fun j =>
  implies (ltN d p) (implies (ltN e p) (implies (ltN i r) (implies (ltN j r)
    (implies (eqN (Assign p r d i) (Assign p r e j))
      (either (both (eqN d e) (eqN i j))
        (both (neN d e) (eqN (addN (successor i) (successor j)) (successor r))))))))))))))

def SoundLaw : Prop :=
allN (fun p => allN (fun r => Sound p r (Assign p r)))

def ExactLaw : Prop :=
allN (fun p => allN (fun r => allN (fun m => iffP (Possible p r m) (leN (Cost p r) m))))

def LimitLaw : Prop :=
allN (fun p => allN (fun r => implies (leN two p) (implies (leN two r)
  (deny (Sound p (successor r) (Assign p r))))))

def DeskLaw : Prop :=
both (both (eqN (Cost four nine) seventeen)
  (both (Possible four nine (power five)) (deny (Possible four nine (power four)))))
  (both (eqN (Assign four nine zero eight) (Assign four nine one zero))
    (both (deny (Together nine zero eight one zero)) (Together ten zero eight one zero)))

theorem rotate_law : RotateLaw := by
  intro p d e lo hd he
  unfold leN two at lo
  unfold ltN at hd he
  unfold both Next ltN neN implies eqN
  by_cases first : d+1=p <;> by_cases second : e+1=p <;>
    simp [choose,sameN,successor,zero,first,second] <;> omega

private theorem half_info (r : Nat) :
    r = half r + half r + spare r ∧ spare r ≤ 1 := by
  unfold half spare
  omega

private theorem room (p i d h : Nat) (a : i<h) (b : d<p) : Pack p i d < h*p := by
  have x := Nat.mul_le_mul_right p a
  rw [Nat.succ_mul] at x
  unfold Pack addN mulN
  omega

private theorem clash (p i j d e : Nat) (hd : d<p) (he : e<p)
    (eq : Pack p i d = Pack p j e) : i = j ∧ d = e := by
  rcases Nat.lt_trichotomy i j with a|a|a
  · have w := room p i d j a hd
    unfold Pack mulN addN at w eq
    omega
  · subst j
    exact ⟨rfl,Nat.add_left_cancel eq⟩
  · have w := room p j e i a he
    unfold Pack mulN addN at w eq
    omega

private theorem slot_rank (p r i : Nat) (hp : 0<p) (bound : i < half r*p + spare r) :
    i/p < r ∧ (i/p < half r ∨ (spare r = 1 ∧ i = half r * p ∧ i/p = half r)) := by
  have := half_info r
  by_cases a : i < half r*p
  · have lt := (Nat.div_lt_iff_lt_mul hp).mpr a
    exact ⟨by omega, .inl lt⟩
  · have e : i = half r*p := by omega
    have d : i/p = half r := by rw [e,Nat.mul_div_cancel _ hp]
    exact ⟨by omega,.inr ⟨by omega,e,d⟩⟩

private theorem clique (p r m : Nat) (hp : 0<p) (f : Policy) (fits : Scope p r m f)
    (ok : Sound p r f) : half r*p+spare r ≤ m := by
  let tag := fun i => f (i%p) (i/p)
  have inRange : Fits (half r*p+spare r) m tag :=
    fun i hi => fits _ _ (Nat.mod_lt _ hp) (slot_rank p r i hp hi).1
  have inj : Separate (half r*p+spare r) tag := by
    intro i j boundI boundJ eq
    obtain ⟨u,a⟩ := slot_rank p r i hp boundI
    obtain ⟨v,b⟩ := slot_rank p r j hp boundJ
    have together : Together r (i%p) (i/p) (j%p) (j/p) := by
      refine ⟨u,v,?_⟩
      have := half_info r
      unfold either eqN leN addN successor
      rcases a with a|⟨s,x,w⟩ <;> rcases b with b|⟨s',y,w'⟩ <;> first | omega | rw [x,y]; exact .inl rfl
    obtain ⟨d,k⟩ := ok _ _ _ _ (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) together eq
    unfold eqN at d k ⊢
    exact (Nat.mod_add_div i p).symm.trans (by rw [d,k,Nat.mod_add_div])
  exact (capacity_law _ _).mp ⟨tag,inRange,(label_law _ _).mpr inj⟩

theorem lower_law : LowerLaw := by
  intro p r m possible
  obtain ⟨f,fits,ok⟩ := possible
  unfold Cost choose sameN zero leN addN mulN maxN
  by_cases pc : p=0
  · simp [pc]
  simp only [pc,decide_false,Bool.false_eq_true,ite_false]
  have hp : 0<p := by omega
  have oneDesk : Separate r (f 0) :=
    fun i j a b e => (ok 0 i 0 j hp hp ⟨a,b,.inl rfl⟩ e).2
  have sameDesk : r ≤ m := (capacity_law r m).mp
    ⟨f 0,(fun _ hi => fits 0 _ hp hi),(label_law _ _).mpr oneDesk⟩
  exact Nat.max_le.mpr ⟨sameDesk,clique _ _ _ hp f fits ok⟩

private theorem shape {p r d i : Nat} (hp : 2≤p) (_hd : d<p) (hi : i<r) :
    (i < half r ∧ Assign p r d i = Pack p i d) ∨
    (i = half r ∧ spare r = 1 ∧ Assign p r d i = half r*p) ∨
    (r-(i+1) < half r ∧ Assign p r d i = Pack p (r-(i+1)) (Next p d)) := by
  have h := half_info r
  have oneDesk : p ≠ 1 := by omega
  by_cases h₁ : i < half r
  · exact .inl ⟨h₁,by simp [Assign,choose,Mirror,sameN,one,early,oneDesk,h₁]⟩
  by_cases h₂ : i < half r + spare r
  · exact .inr (.inl ⟨by omega,by omega,by
      simp [Assign,choose,Mirror,sameN,one,early,oneDesk,h₁,addN,h₂,mulN]⟩)
  · exact .inr (.inr ⟨by omega,by
      simp [Assign,choose,Mirror,sameN,one,early,oneDesk,h₁,addN,h₂,subN,successor]⟩)

theorem range_law : RangeLaw := by
  intro p r d i hd hi
  unfold ltN at hd hi ⊢
  have nz : p ≠ 0 := by omega
  simp only [Cost,choose,sameN,zero,nz,decide_false,Bool.false_eq_true,ite_false,maxN,addN,mulN]
  by_cases solo : p=1
  · have e : Assign p r d i = i := by simp [Assign,choose,sameN,one,solo]
    rw [e];omega
  have hp : 2 ≤ p := by omega
  rcases shape hp hd hi with ⟨s,e⟩ | ⟨_,s,e⟩ | ⟨s,e⟩
  · rw [e]
    have := room p i d _ s hd
    omega
  · rw [e];omega
  · have next : Next p d<p := (rotate_law p d d hp hd hd).1.1
    rw [e]
    have := room p _ _ _ s next
    omega

theorem frontier_law : FrontierLaw := by
  intro p r d i e j hd he hi hj same
  unfold ltN at hd he hi hj
  unfold eqN at same
  unfold either both eqN neN addN successor
  by_cases solo : p=1
  · have x : ∀ a b, Assign p r a b=b := by intros; simp [Assign,choose,sameN,one,solo]
    rw [x,x] at same
    omega
  have hp : 2≤p := by omega
  obtain ⟨⟨u,ne⟩,inj⟩ := rotate_law p d e hp hd he
  obtain ⟨v,nf⟩ := (rotate_law p e e hp he he).1
  unfold ltN at u v
  unfold neN at ne nf
  have hv := half_info r
  rcases shape hp hd hi with ⟨a,b⟩ | ⟨a,c,b⟩ | ⟨a,b⟩ <;>
    rcases shape hp he hj with ⟨s,t⟩ | ⟨s,k,t⟩ | ⟨s,t⟩ <;> rw [b,t] at same
  · have := clash p _ _ _ _ hd he same
    omega
  · have := room p _ _ _ a hd
    omega
  · have := clash p _ _ _ _ hd v same
    omega
  · have := room p _ _ _ s he
    omega
  · omega
  · have := room p _ _ _ s v
    omega
  · have := clash p _ _ _ _ u he same
    omega
  · have := room p _ _ _ a u
    omega
  · have z := clash p _ _ _ _ u v same
    have equal : d=e := inj z.2
    omega

theorem sound_law : SoundLaw := by
  intro p r d i e j hd he co eq
  obtain ⟨hi,hj,c⟩ := co
  rcases frontier_law p r d i e j hd he hi hj eq with u|⟨ne,late⟩
  · exact u
  · unfold either eqN leN addN successor at c
    unfold eqN addN successor at late
    unfold neN at ne
    omega

theorem exact_law : ExactLaw := by
  intro p r m
  constructor
  · exact lower_law p r m
  · intro h
    exact ⟨Assign p r,(fun d i hd hi => Nat.lt_of_lt_of_le (range_law _ _ _ _ hd hi) h),
      sound_law _ _⟩

theorem limit_law : LimitLaw := by
  intro p r hp hr larger
  change 2≤p at hp
  change 2≤r at hr
  have h := half_info r
  have earlyRank : 0 < half r := by omega
  have notEarly : ¬r-1 < half r := by omega
  have late : ¬r-1 < half r+spare r := by omega
  have a : Assign p r 1 0 = Pack p 0 1 := by
    simp [Assign,Mirror,choose,sameN,early,one,show p ≠ 1 by omega,earlyRank]
  have b : Assign p r 0 (r-1) = Pack p 0 1 := by
    have x : Next p 0 = 1 := by simp [Next,choose,sameN,successor,show 1 ≠ p by omega]
    simp only [Assign,Mirror,choose,sameN,early,one,subN,successor,addN,
      show p ≠ 1 by omega, notEarly,late,x,decide_false,Bool.false_eq_true,ite_false,
      show r-(r-1+1)=0 by omega]
  have co : Together (successor r) 0 (r-1) 1 0 :=
    ⟨show r-1<r+1 by omega,show 0<r+1 by omega,.inr (by unfold leN successor addN;omega)⟩
  have bad := (larger _ _ _ _ (show 0<p by omega) hp co (b.trans a.symm)).1
  cases bad

theorem desk_law : DeskLaw := by
  refine ⟨⟨rfl,(exact_law _ _ _).mpr (show 17 ≤ 32 by decide),
    fun h => (show ¬17≤16 by decide) ((exact_law _ _ _).mp h)⟩,rfl,?_,?_⟩
  · unfold deny Together both ltN either eqN leN addN successor
    decide
  · unfold Together both ltN either eqN leN addN successor
    decide

end Isolated
