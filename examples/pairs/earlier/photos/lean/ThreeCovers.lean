import TwoCovers

/-! All-but-one privacy for a single hidden fault. Indices start at zero. -/
namespace ThreeCovers
open TwoCovers

def three : Nat := 3
def five : Nat := 5
def seven : Nat := 7
def eight : Nat := 8
def nine : Nat := 9
def seventeen : Nat := 17
def notBit (b : Bool) := !b
def orBit (a b : Bool) := a || b
def eqBit (a b : Nat) := decide (a = b)
def asN (a : Bool) : Nat := if a then 1 else 0
def someWorld (p : (Nat → Mask) → Prop) := ∃ f, p f
def offBit (b : Bool) := b = false
def deniedP (p : Prop) := ¬p

def everyBit : Nat → Mask → Bool
  | 0, _ => true
  | k+1, p => everyBit k p && p k

def Keep : Nat → (Nat → Mask) → Nat → Mask :=
fun d f h j => everyBit d (fun i => orBit (eqBit i h) (f i j))

def Width : Nat → Mask → Nat :=
fun m p => accumulate m (fun j => asN (p j))

def Breaks : Nat → Nat → Nat → (Nat → Mask) → Prop :=
fun m d s f =>
  both (allN (fun h => implies (below h d) (Unseen m s (Keep d f h))))
    (Known m s (Keep d f d))

def Limit : Nat → Nat → Nat → (Nat → Mask) → Prop :=
fun m d b f => allN (fun i => implies (below i d) (atMost (Width m (f i)) b))

def Band : Nat → Mask :=
fun a j => andBit (leBit a j) (leBit j (nextN a))

def Weave : Nat → Nat → Mask :=
fun d i j =>
  andBit (leBit j (plus d d)) (notBit (Band (nextN (plus i i)) j))

def TestLaw : Prop :=
allN (fun m => allN (fun d => allN (fun s => implies (below s two)
  (allWorld (fun f =>
    iffP (Breaks m d s f)
      (both (allN (fun h => implies (below h d) (Zigzag m (Keep d f h))))
        (One m (Keep d f d))))))))

def PriceLaw : Prop :=
allN (fun m => allN (fun d => allN (fun s => implies (below s two)
  (allWorld (fun f => implies (Breaks m d s f)
    (both (below (plus d d) m)
      (allN (fun i => implies (below i d)
        (atMost (plus d d) (nextN (Width m (f i))))))))))))

def WeaveLaw : Prop :=
allN (fun m => allN (fun d => allN (fun s => implies (below s two)
  (implies (below zero d) (implies (below (plus d d) m)
    (both (Breaks m d s (Weave d))
      (allN (fun i => implies (below i d)
        (equalN (nextN (Width m (Weave d i))) (plus d d))))))))))

def SharpLaw : Prop :=
allN (fun m => allN (fun d => allN (fun s => allN (fun b =>
  implies (below zero d) (implies (below s two)
    (iffP (someWorld (fun f => both (Breaks m d s f) (Limit m d b f)))
      (both (below (plus d d) m) (atMost (plus d d) (nextN b)))))))))

def Interval : Nat → Mask → Prop :=
fun m p =>
  allN (fun i => allN (fun j => allN (fun k =>
    implies (Accept m p i) (implies (Accept m p k)
      (implies (atMost i j) (implies (atMost j k) (onBit (p j))))))))

def StraightLaw : Prop :=
allN (fun m => allN (fun d => allN (fun s => implies (below s two)
  (implies (below two d) (allWorld (fun f =>
    implies (allN (fun i => implies (below i d) (Interval m (f i))))
      (deniedP (Breaks m d s f))))))))

def LastWidth : Nat → Nat → Nat → Nat :=
fun s r t => parity (plus (plus s r) t)

def FlipLaw : Prop :=
allN (fun s => allN (fun r => allN (fun t =>
  implies (below s two) (implies (below r two) (implies (below t two)
    (both (equalN (LastWidth s r t) (LastWidth (flipN s) (flipN r) t))
      (both (equalN (LastWidth s r t) (LastWidth (flipN s) r (flipN t)))
        (different (LastWidth s r t) (LastWidth (flipN s) r t)))))))))

def CoinLaw : Prop :=
allN (fun m => implies (below two m)
  (allN (fun j => implies (below j m)
    (allN (fun k => implies (below k m)
      (allN (fun s => implies (below s two)
        (allN (fun t => implies (below t two)
          (allN (fun a => implies (below a two)
            (allN (fun b => implies (below b two)
              (allN (fun u => implies (below u two)
                (allN (fun v => implies (below v two)
                  (implies (Same m j a k u)
                    (implies (Same m j b k v)
                      (implies (Same m j (LastWidth s a b) k (LastWidth t u v))
                        (both (equalN j k) (equalN s t))))))))))))))))))))))

def ThreeLaw : Prop :=
allN (fun m => allN (fun b => allN (fun s => implies (below s two)
  (iffP (someWorld (fun f => both (Breaks m three s f) (Limit m three b f)))
    (both (atMost seven m) (atMost five b))))))

def EightLaw : Prop :=
allN (fun s => implies (below s two)
  (both (Breaks seventeen eight s (Weave eight))
    (deniedP (someWorld (fun f => Breaks seventeen nine s f)))))

def Selected : Nat → (Nat → Mask) → Mask → Mask :=
fun d f p j => everyBit d (fun i => orBit (notBit (p i)) (f i j))

def SubLaw : Prop :=
allN (fun m => allN (fun d => allN (fun s =>
  allWorld (fun f => implies (Breaks m d s f)
    (allMask (fun p => allN (fun h => implies (below h d)
      (implies (offBit (p h)) (Unseen m s (Selected d f p))))))))))

def Matches : Nat → Nat → Nat → Nat → Nat → Nat → Nat :=
fun h s u v a b =>
  times (pickN (pickN h zero b a) u one zero)
    (pickN (pickN h two b (LastWidth s a b)) v one zero)

def Tickets : Nat → Nat → Nat → Nat → Nat :=
fun h s u v =>
  plus (plus (Matches h s u v zero zero) (Matches h s u v zero one))
    (plus (Matches h s u v one zero) (Matches h s u v one one))

def BalanceLaw : Prop :=
allN (fun h => allN (fun s => allN (fun u => allN (fun v =>
  implies (below h three) (implies (below s two)
    (implies (below u two) (implies (below v two)
      (equalN (Tickets h s u v) one))))))))

def Reading : Nat → Nat → Nat → Nat → Nat → Nat → Prop :=
fun h s u v a b =>
  either (both (equalN h zero) (both (equalN b u) (equalN (LastWidth s a b) v)))
    (either (both (equalN h one) (both (equalN a u) (equalN (LastWidth s a b) v)))
      (both (equalN h two) (both (equalN a u) (equalN b v))))

def MatchLaw : Prop :=
allN (fun h => implies (below h three)
  (allN (fun s => allN (fun u => allN (fun v => allN (fun a => allN (fun b =>
    iffP (equalN (Matches h s u v a b) one) (Reading h s u v a b))))))))

variable {m d s : Nat} {f : Nat → Mask}

private theorem bits (d : Nat) (p : Mask) :
    everyBit d p = true ↔ ∀ i < d, p i = true := by
  induction d with
  | zero => simp [everyBit]
  | succ d ih =>
    rw [everyBit, Bool.and_eq_true_iff, ih]
    constructor
    · rintro ⟨h,e⟩ i hi
      by_cases last : i = d
      · exact last ▸ e
      · exact h i (by omega)
    · intro h
      exact ⟨fun i hi => h i (by omega),h d (by omega)⟩

theorem keep_iff (d : Nat) (f : Nat → Mask) (h j : Nat) :
    Keep d f h j = true ↔ ∀ i < d, i ≠ h → f i j = true := by
  simp only [Keep,bits,orBit,eqBit,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · intro p i hi ne
    exact (p i hi).resolve_left ne
  · intro p i hi
    by_cases e : i = h
    · exact Or.inl e
    · exact Or.inr (p i hi e)

theorem all_iff (d : Nat) (f : Nat → Mask) (j : Nat) :
    Keep d f d j = true ↔ ∀ i < d, f i j = true := by
  rw [keep_iff]
  exact ⟨fun h i hi => h i hi (by omega),fun h i hi _ => h i hi⟩

theorem test_law : TestLaw := by
  intro m d s hs f
  constructor
  · rintro ⟨h,k⟩
    exact ⟨fun i hi => (unseen_law m s _).mp (h i hi), (known_law m s hs _).mp k⟩
  · rintro ⟨h,k⟩
    exact ⟨fun i hi => (unseen_law m s _).mpr (h i hi), (known_law m s hs _).mpr k⟩

private theorem step (p : Mask) (m : Nat) :
    Width (m+1) p = Width m p + asN (p m) := rfl

private theorem mono {p q : Mask}
    (sub : ∀ j < m, q j = true → p j = true) :
    Width m q ≤ Width m p := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    rw [step,step]
    have h := ih (fun j hj => sub j (by omega))
    have e := sub m (by omega)
    cases a : q m <;> cases b : p m <;> simp [asN,a,b] at * <;> omega

private theorem extra {p q : Mask} {k : Nat}
    (sub : ∀ j < m, q j = true → p j = true)
    (hk : k < m) (a : p k = true) (b : q k = false) :
    Width m q + 1 ≤ Width m p := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [step,step]
    have sub' : ∀ j < m, q j = true → p j = true := fun j hj => sub j (by omega)
    by_cases last : k = m
    · subst k
      have e := mono sub'
      simp [a,b,asN,e]
    · have e := ih sub' (by omega)
      have g := sub m (by omega)
      cases l : q m <;> cases r : p m <;> simp [asN,l,r] at * <;> omega

private theorem drop_two {p q : Mask} {a b : Nat}
    (sub : ∀ j < m, q j = true → p j = true)
    (ha : a < m) (hb : b < m) (ne : a ≠ b)
    (pa : p a = true) (pb : p b = true)
    (qa : q a = false) (qb : q b = false) :
    Width m q + 2 ≤ Width m p := by
  let r : Mask := fun j => if j = a then true else q j
  have first : Width m q + 1 ≤ Width m r := by
    apply extra (k:=a) _ ha (by simp [r]) qa
    intro j _ h
    simp [r,h]
  have next : Width m r + 1 ≤ Width m p := by
    apply extra (k:=b) _ hb pb (by simp [r,Ne.symm ne,qb])
    intro j hj h
    by_cases eq : j = a
    · exact eq ▸ pa
    · exact sub j hj (by simpa [r,eq] using h)
  omega

/-- The two locations that return if h is withheld must fail exactly h. -/
def Escapes (m d : Nat) (f : Nat → Mask) (h j : Nat) :=
  j < m ∧ f h j = false ∧ ∀ i < d, i ≠ h → f i j = true

theorem two_returns (hs : s < 2) (leak : Breaks m d s f) (h : Nat) (hh : h < d) :
    ∃ a b, a ≠ b ∧ Escapes m d f h a ∧ Escapes m d f h b := by
  obtain ⟨z,x,hx,only⟩ := (test_law m d s hs f).mp leak
  have restore : ∀ j, Accept m (Keep d f h) j → j ≠ x → Escapes m d f h j := by
    rintro j ⟨fit,p⟩ ne
    have r := (keep_iff _ _ _ _).mp p
    refine ⟨fit,?_,r⟩
    cases v : f h j with
    | false => rfl
    | true =>
      exfalso
      apply ne
      apply only j
      refine ⟨fit,(all_iff _ _ _).mpr ?_⟩
      intro i hi
      by_cases e : i = h
      · exact e ▸ v
      · exact r i hi e
  obtain ⟨a,b,c,ha,hb,hc,ab,bc,_⟩ := z h hh
  unfold below at ab bc
  by_cases left : a = x
  · exact ⟨b,c,by omega,restore b hb (by omega),restore c hc (by omega)⟩
  by_cases mid : b = x
  · exact ⟨a,c,by omega,restore a ha left,restore c hc (by omega)⟩
  exact ⟨a,b,by omega,restore a ha left,restore b hb mid⟩

private def base (d : Nat) (f : Nat → Mask) (i : Nat) : Mask :=
  if i < d then f i else fun _ => true

private def stage (d : Nat) (f : Nat → Mask) (i t : Nat) : Mask :=
  fun j => base d f i j && Keep t f t j

private theorem atStage (i t j : Nat) :
    stage d f i t j = true ↔
      (i < d → f i j = true) ∧ ∀ h < t, f h j = true := by
  simp only [stage,Bool.and_eq_true_iff,all_iff,base]
  split <;> simp_all <;> omega

private theorem width_all (m : Nat) : Width m (fun _ => true) = m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [step,ih]; rfl

private theorem loss (hs : s < 2) (leak : Breaks m d s f)
    (i t : Nat) (ht : t ≤ d) :
    Width m (stage d f i t) + (2*t) ≤ Width m (base d f i) + (if i < t then 2 else 0) := by
  induction t with
  | zero =>
    have sub : ∀ j < m, stage d f i 0 j = true → base d f i j = true :=
      fun _ _ h => (Bool.and_eq_true_iff.mp h).1
    simpa using mono sub
  | succ t ih =>
    have old := ih (by omega)
    have sub : ∀ j < m, stage d f i (t+1) j = true → stage d f i t j = true := by
      intro j _ e
      obtain ⟨x,y⟩ := (atStage _ _ _).mp e
      exact (atStage _ _ _).mpr ⟨x,fun h hh => y h (by omega)⟩
    by_cases skip : i = t
    · have le := mono sub
      split at old <;> split <;> omega
    have gain : ∀ j, Escapes m d f t j →
        stage d f i t j = true ∧ stage d f i (t+1) j = false := by
      rintro j ⟨_,no,yes⟩
      refine ⟨(atStage _ _ _).mpr ⟨fun hi => yes i hi skip,
        fun h hh => yes h (by omega) (by omega)⟩,?_⟩
      cases e : stage d f i (t+1) j with
      | false => rfl
      | true =>
        have good := ((atStage _ _ _).mp e).2 t (by omega)
        rw [no] at good
        contradiction
    obtain ⟨a,b,ne,ha,hb⟩ := two_returns hs leak t ht
    have diff := drop_two sub ha.1 hb.1 ne (gain a ha).1 (gain b hb).1
      (gain a ha).2 (gain b hb).2
    split at old <;> split <;> omega

theorem price_law : PriceLaw := by
  intro m d s hs f leak
  obtain ⟨x,hx,_⟩ := (known_law m s hs _).mp leak.2
  have bound (i : Nat) :
      1 + 2*d ≤ Width m (base d f i) + (if i < d then 2 else 0) := by
    have all := (all_iff _ _ _).mp hx.2
    have yes : stage d f i d x = true := (atStage _ _ _).mpr ⟨all i,all⟩
    have lower := extra (p:=stage d f i d) (q:=fun _ => false)
      (fun _ _ h => by contradiction) hx.1 yes rfl
    have upper := loss hs leak i d (Nat.le_refl d)
    omega
  constructor
  · have e := bound d
    simp only [base,Nat.lt_irrefl,↓reduceIte,width_all] at e
    unfold below plus
    omega
  · intro i hi
    have e := bound i
    change i < d at hi
    simp only [base,hi,↓reduceIte] at e
    unfold atMost plus nextN
    omega

theorem weave_iff (d i j : Nat) :
    Weave d i j = true ↔ j ≤ 2*d ∧ (j < 2*i+1 ∨ 2*i+2 < j) := by
  unfold Weave Band andBit leBit plus notBit nextN
  by_cases a : j ≤ d+d <;> by_cases b : i+i+1 ≤ j <;> by_cases c : j ≤ i+i+1+1 <;>
    simp [a,b,c] <;> omega

private theorem width_prefix (m a : Nat) :
    Width m (fun j => decide (j ≤ a)) = min m (a+1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [step,ih]
    unfold asN
    split <;> rename_i h
    · have := of_decide_eq_true h
      omega
    · have no : ¬m ≤ a := fun e => h (decide_eq_true e)
      omega

private theorem pattern (m d s : Nat) (hs : s < 2) (hd : 0 < d) (hm : 2*d < m) :
    Breaks m d s (Weave d) := by
  apply (test_law m d s hs _).mpr
  have first (h : Nat) : Accept m (Keep d (Weave d) h) 0 := by
    refine ⟨show 0 < m by omega, (keep_iff _ _ _ _).mpr ?_⟩
    intro i _ _
    rw [weave_iff]
    omega
  constructor
  · intro h hh
    change h < d at hh
    refine ⟨0,2*h+1,2*h+2,first h,?_,?_,?_,?_,?_,?_⟩
    · refine ⟨show 2*h+1 < m by omega, (keep_iff _ _ _ _).mpr ?_⟩
      intro i _ ne
      rw [weave_iff]
      omega
    · refine ⟨show 2*h+2 < m by omega, (keep_iff _ _ _ _).mpr ?_⟩
      intro i _ ne
      rw [weave_iff]
      omega
    · unfold below; omega
    · unfold below; omega
    · unfold different parity; omega
    · unfold different parity; omega
  · refine ⟨0,first d,?_⟩
    intro j hj
    have all := (all_iff _ _ _).mp hj.2
    have bd := (weave_iff _ _ _).mp (all 0 hd)
    unfold equalN
    by_cases z : j = 0
    · exact z
    · have bad := (weave_iff _ _ _).mp (all ((j-1)/2) (by omega))
      omega

theorem weave_law : WeaveLaw := by
  intro m d s hs hd hm
  change 0 < d at hd
  change d+d < m at hm
  have leak := pattern m d s hs hd (by omega)
  refine ⟨leak,?_⟩
  intro i hi
  change i < d at hi
  have lower := (price_law m d s hs _ leak).2 i hi
  let full : Mask := fun j => decide (j ≤ 2*d)
  have sub : ∀ j < m, Weave d i j = true → full j = true :=
    fun j _ a => decide_eq_true ((weave_iff d i j).mp a).1
  have no : ∀ j, 2*i+1 ≤ j → j ≤ 2*i+2 → Weave d i j = false := by
    intro j a b
    cases e : Weave d i j with
    | false => rfl
    | true => have := (weave_iff _ _ _).mp e; omega
  have upper := drop_two (a:=2*i+1) (b:=2*i+2) sub (by omega) (by omega) (by omega)
    (decide_eq_true (by omega)) (decide_eq_true (by omega))
    (no _ (by omega) (by omega)) (no _ (by omega) (by omega))
  unfold full at upper
  rw [width_prefix] at upper
  simp only [atMost,equalN,nextN,plus] at lower ⊢
  omega

theorem sharp_law : SharpLaw := by
  intro m d s b hd hs
  change 0 < d at hd
  constructor
  · rintro ⟨f,h,cost⟩
    obtain ⟨low,high⟩ := price_law m d s hs f h
    have bound := high 0 hd
    have upper := cost 0 hd
    exact ⟨low,Nat.le_trans bound (Nat.succ_le_succ upper)⟩
  · rintro ⟨fit,cap⟩
    obtain ⟨w,x⟩ := weave_law m d s hs hd fit
    refine ⟨Weave d,w,?_⟩
    intro i hi
    have e := x i hi
    simp only [equalN,atMost,nextN] at e cap ⊢
    omega

theorem three_law : ThreeLaw := by
  intro m b s hs
  have a := sharp_law m 3 s b (show 0 < 3 by decide) hs
  simp only [iffP,both,three,seven,five,below,atMost,plus,nextN] at a ⊢
  exact a.trans (by omega)

theorem eight_law : EightLaw := by
  intro s hs
  refine ⟨(weave_law 17 8 s hs (show 0 < 8 by decide) (show 8+8 < 17 by decide)).1,?_⟩
  rintro ⟨f,h⟩
  exact (show ¬18 < 17 by decide) (price_law 17 9 s hs f h).1

/-- Three excluded rivals cannot each lie outside an interval containing
the other two. This is a statement about linear order, not circular arcs. -/
theorem straight_law : StraightLaw := by
  intro m d s hs big f intervals leak
  change 2 < d at big
  obtain ⟨a,_,_,ha,_⟩ := two_returns hs leak 0 (by omega)
  obtain ⟨b,_,_,hb,_⟩ := two_returns hs leak 1 (by omega)
  obtain ⟨c,_,_,hc,_⟩ := two_returns hs leak 2 big
  have outside : ∀ i j k x y z, i < d → i ≠ j → i ≠ k →
      Escapes m d f i x → Escapes m d f j y → Escapes m d f k z →
      ¬(y ≤ x ∧ x ≤ z) := by
    rintro i j k x y z hi u v hx hy hz ⟨l,r⟩
    have e : f i x = true := intervals i hi y x z ⟨hy.1,hy.2.2 i hi u⟩
      ⟨hz.1,hz.2.2 i hi v⟩ l r
    rw [hx.2.1] at e
    contradiction
  have a1 := outside _ _ _ _ _ _ (by omega) (by decide) (by decide) ha hb hc
  have a2 := outside _ _ _ _ _ _ (by omega) (by decide) (by decide) ha hc hb
  have b1 := outside _ _ _ _ _ _ (by omega) (by decide) (by decide) hb ha hc
  have b2 := outside _ _ _ _ _ _ (by omega) (by decide) (by decide) hb hc ha
  have c1 := outside _ _ _ _ _ _ big (by decide) (by decide) hc ha hb
  have c2 := outside _ _ _ _ _ _ big (by decide) (by decide) hc hb ha
  omega

theorem flip_law : FlipLaw := by
  intro s r t hs hr ht
  simp only [below,two,both,LastWidth,equalN,parity,plus,flipN,different] at *
  omega

theorem coin_law : CoinLaw := by
  intro m hm j hj k hk s hs t ht a ha b hb u hu v hv x y z
  have first := (read_mask_law m hm j hj k hk a ha u hu).mp x
  have second := (read_mask_law m hm j hj k hk b hb v hv).mp y
  have bit : ∀ p q r, below (LastWidth p q r) two := by
    intro p q r
    unfold below LastWidth parity two
    omega
  have third := (read_mask_law m hm j hj k hk _ (bit s a b) _ (bit t u v)).mp z
  simp only [below,two,both,equalN,LastWidth,parity,plus] at hs ht first second third ⊢
  omega

/-- Discarding even more of the reports cannot eliminate either witness. -/
theorem sub_law : SubLaw := by
  intro m d s f leak p h fit skip
  have lift : ∀ j, Accept m (Keep d f h) j → Accept m (Selected d f p) j := by
    rintro j ⟨hj,ok⟩
    refine ⟨hj,(bits _ _).mpr ?_⟩
    intro i hi
    by_cases e : i = h
    · subst i
      change p h = false at skip
      simp [orBit,notBit,skip]
    · have yes := (keep_iff _ _ _ _).mp ok i hi e
      simp [orBit,yes]
  intro i hi
  obtain ⟨a,b,x,y,ne⟩ := leak.1 h fit i hi
  exact ⟨a,b,lift a x,lift b y,ne⟩

/-- With one visit hidden, every ordered pair of widths has precisely
one of the four equally weighted coin histories at each fixed sale bit. -/
theorem balance_law : BalanceLaw := by
  intro h s u v hh hs hu hv
  simp only [below,three,two] at hh hs hu hv
  have ph : h = 0 ∨ h = 1 ∨ h = 2 := by omega
  have ps : s = 0 ∨ s = 1 := by omega
  have pu : u = 0 ∨ u = 1 := by omega
  have pv : v = 0 ∨ v = 1 := by omega
  rcases ph with rfl|rfl|rfl <;> rcases ps with rfl|rfl <;>
    rcases pu with rfl|rfl <;> rcases pv with rfl|rfl <;> rfl

/-- A balanced total alone cannot tell us that the lookup used the requested
pair. Check the identity of every counted coin history as well. -/
theorem match_law : MatchLaw := by
  intro h hh s u v a b
  change h < 3 at hh
  have ph : h = 0 ∨ h = 1 ∨ h = 2 := by omega
  rcases ph with rfl|rfl|rfl <;>
    simp [iffP,equalN,Matches,Reading,either,both,pickN,times,one,two,zero] <;>
    (repeat' split) <;> simp_all

end ThreeCovers
