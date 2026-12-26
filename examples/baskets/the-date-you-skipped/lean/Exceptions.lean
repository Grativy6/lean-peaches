import Calendar

/-! Only one reference run is audited. A report can name the same
    competing receipt every day while changing its proposed history. -/
namespace Exceptions
open RunNames Retired Keep Roof Fingerprint Partner Dispatch Calendar

def someScope (p : Scope → Prop) := ∃ d,p d

def Skip : Nat → Seen :=
fun a k => notB (sameN k a)

def Hole : Nat → Seen → Prop :=
fun t w => someN (fun a => both (ltN a t) (eqB (w a) off))

def Rival : Nat → Nat → Seen → Scope → Nat → Seen → Nat → Seen → Prop :=
fun n t w d i s j r => both (ltN j n) (both (neN i j)
  (both (d j r) (Compatible n t w i s j r)))

def Trap : Nat → Nat → Scope → Nat → Seen → Prop :=
fun n t d i s => both (allN (fun a => implies (ltN a t) (Alternative n t (Skip a) d i s)))
  (deny (Alternative n t allOn d i s))

def Defect : Nat → Nat → Bool → Seen → Prop :=
fun t a b r => both (eqB (r a) b) (Constant t (Skip a) r (notB b))

def Shape : Nat → Nat → Scope → Nat → Seen → Prop :=
fun n t d i s => both (Constant t allOn s (s zero))
  (both (deny (Opposite n t allOn d i (s zero)))
    (allN (fun a => implies (ltN a t) (someSeen (fun r =>
      both (d (Turn n (s zero) i) r) (Defect t a (s zero) r))))))

def TableOf : Nat → Nat → Nat → Scope → Nat → Seen → (Nat → Nat) → Points → Prop :=
fun n t m d i s ids rs => allN (fun a => implies (ltN a t)
  (someN (fun k => both (ltN k m) (Rival n t (Skip a) d i s (ids k) (rs k)))))

def CanFool : Nat → Nat → Nat → Prop :=
fun n t m => someN (fun i => someSeen (fun s =>
  someMap (fun ids => somePoints (fun rs =>
    someScope (fun d => both (ltN i n) (both (d i s)
      (both (TableOf n t m d i s ids rs) (deny (Alternative n t allOn d i s)))))))))

def Spike : Nat → Seen :=
fun a k => sameN a k

def Shop : Nat → Scope :=
fun t j r => either
  (both (eqN j one) (someN (fun a => both (ltN a t)
    (allN (fun k => eqB (r k) (Spike a k))))))
  (both (neN j one) (allN (fun k => eqB (r k) lit)))

def EveryPair : Nat → Nat → Scope → Nat → Seen → Prop :=
fun n t d i s => allN (fun a => allN (fun b => implies (ltN a t)
  (implies (ltN b t) (Alternative n t (Dates a b) d i s))))

def TestLaw : Prop :=
allN (fun n => allN (fun t => allScope (fun d => allN (fun i => allSeen (fun s =>
  iffP (Trap n t d i s)
    (allSeen (fun w => iffP (Alternative n t w d i s) (Hole t w))))))))

def UnionLaw : Prop :=
allN (fun n => allN (fun t => allScope (fun d => allN (fun i => allSeen (fun s =>
  allN (fun a => allN (fun b => allN (fun j => allSeen (fun r =>
    implies (neN a b) (implies (Rival n t (Skip a) d i s j r)
      (implies (Rival n t (Skip b) d i s j r) (Rival n t allOn d i s j r))))))))))))

def PanelLaw : Prop :=
allN (fun n => allN (fun t => allN (fun m => allScope (fun d => allN (fun i => allSeen (fun s =>
  allMap (fun ids => allPoints (fun rs =>
    implies (TableOf n t m d i s ids rs)
      (implies (deny (Alternative n t allOn d i s)) (leN t m))))))))))

def PairLaw : Prop :=
allN (fun n => allN (fun t => allScope (fun d => allN (fun i => allSeen (fun s =>
  implies (leN three t) (implies (Trap n t d i s) (EveryPair n t d i s)))))))

def ConstantLaw : Prop :=
allN (fun n => allN (fun t => allScope (fun d => allN (fun i => allSeen (fun s =>
  implies (leN three n) (implies (ltN i n) (implies (EveryPair n t d i s) (Level t s))))))))

def RivalLaw : Prop :=
allN (fun n => allN (fun t => allScope (fun d => allN (fun i => allSeen (fun s =>
  allN (fun a => allN (fun j => allSeen (fun r =>
    implies (leN three n) (implies (leN three t) (implies (ltN i n)
      (implies (Trap n t d i s) (implies (ltN a t) (implies (Rival n t (Skip a) d i s j r)
        (both (eqN j (Turn n (s zero) i)) (Defect t a (s zero) r)))))))))))))))

def ShapeLaw : Prop :=
allN (fun n => allN (fun t => allScope (fun d => allN (fun i => allSeen (fun s =>
  implies (leN three n) (implies (leN three t) (implies (ltN i n)
    (iffP (Trap n t d i s) (Shape n t d i s)))))))))

def AdmitLaw : Prop :=
allN (fun t => allN (fun j => implies (ltN zero t) (someSeen (Shop t j))))

def ConstructionLaw : Prop :=
allN (fun n => allN (fun t => implies (leN three n) (implies (leN two t)
  (both (Shop t zero allOn)
    (both (Trap n t (Shop t) zero allOn)
      (TableOf n t t (Shop t) zero allOn (fun _ => one) Spike))))))

def ExactLaw : Prop :=
allN (fun n => allN (fun t => allN (fun m => implies (leN three n)
  (implies (leN two t) (iffP (CanFool n t m) (leN t m))))))

def TwoLaw : Prop :=
both (Trap three two Free zero (Spike zero))
  (deny (Shape three two Free zero (Spike zero)))

def DifferentLaw : Prop :=
allN (fun n => allN (fun t => implies (leN three n) (implies (leN two t)
  (deny (Protected n t (Dates zero one) (Shop t))))))

private theorem skip {a k : Nat} (h : k≠a) : Skip a k=true := by
  simp [Skip,notB,sameN,h]

private theorem skipped {a k t : Nat} (h : Watched t (Skip a) k) : k≠a := by
  intro ka
  subst k
  have f : Skip a a=true := h.2
  simp [Skip,notB,sameN] at f

private theorem rival_alt {n t w d i s j r} (v : Rival n t w d i s j r) :
    Alternative n t w d i s :=
  ⟨j,v.1,v.2.1,r,v.2.2⟩

theorem test_law : TestLaw := by
  intro n t d i s
  constructor
  · rintro ⟨miss,blocked⟩ w
    constructor
    · rintro ⟨j,hj,ne,r,p,a⟩
      apply Classical.byContradiction
      intro none
      refine blocked ⟨j,hj,ne,r,p,?_⟩
      intro k hk
      have e : w k=true := by
        cases u : w k with
        | false => exact (none ⟨k,hk.1,u⟩).elim
        | true => rfl
      exact a k ⟨hk.1,e⟩
    · rintro ⟨a,ha,off⟩
      obtain ⟨j,hj,ne,r,p,b⟩ := miss a ha
      refine ⟨j,hj,ne,r,p,?_⟩
      intro k hk
      have h : k≠a := by
        intro z
        subst k
        exact Bool.noConfusion (show true=false from Eq.trans (Eq.symm hk.2) off)
      exact b k ⟨hk.1,skip h⟩
  · intro e
    constructor
    · intro a ha
      apply (e _).mpr
      exact ⟨a,ha,by simp [eqB,Skip,sameN,notB,off]⟩
    · intro z
      obtain ⟨a,_,h⟩ := (e _).mp z
      exact Bool.noConfusion (show true=false from h)

theorem union_law : UnionLaw := by
  intro n t d i s a b j r ne x y
  refine ⟨x.1,x.2.1,x.2.2.1,?_⟩
  intro k hk
  by_cases e : k=a
  · subst k
    exact y.2.2.2 a ⟨hk.1,skip ne⟩
  · exact x.2.2.2 k ⟨hk.1,skip e⟩

private theorem finite_choice {t : Nat} {p : Nat → Nat → Prop}
    (h : ∀ a,a<t → ∃ k,p a k) : ∃ f : Nat → Nat, ∀ a,a<t → p a (f a) := by
  induction t with
  | zero => exact ⟨id,fun _ e => (Nat.not_lt_zero _ e).elim⟩
  | succ t ih =>
    obtain ⟨f,z⟩ := ih (fun a ha => h a (Nat.lt_succ_of_lt ha))
    obtain ⟨k,x⟩ := h t (Nat.lt_succ_self _)
    refine ⟨fun a => if a=t then k else f a,?_⟩
    intro a ha
    by_cases e : a=t
    · subst a
      simpa using x
    · simpa [e] using z a (by omega)

theorem panel_law : PanelLaw := by
  intro n t m d i s ids rs table blocked
  obtain ⟨tag,proof⟩ := finite_choice (t:=t)
    (p:=fun a k => k<m ∧ Rival n t (Skip a) d i s (ids k) (rs k)) table
  apply (capacity_law t m).mp
  refine ⟨tag,fun k h => (proof k h).1,(label_law _ _).mpr ?_⟩
  intro a b ha hb e
  by_cases x : a=b
  · exact x
  · have z := (proof a ha).2
    rw [show tag a=tag b from e] at z
    exact (blocked (rival_alt (union_law _ _ _ _ _ _ _ _ _ x z (proof b hb).2))).elim

private theorem third {t : Nat} (ht : 3≤t) (a b : Nat) :
    ∃ k,k<t ∧ k≠a ∧ k≠b := by
  by_cases x : 0=a ∨ 0=b
  · by_cases y : 1=a ∨ 1=b
    · exact ⟨2,by omega⟩
    · exact ⟨1,by omega⟩
  · exact ⟨0,by omega⟩

theorem pair_law : PairLaw := by
  intro n t d i s ht p a b _ _
  obtain ⟨k,hk,u,v⟩ := third ht a b
  apply ((test_law _ _ _ _ _).mp p (Dates a b)).mpr
  exact ⟨k,hk,by simp [Dates,sameN,eqB,off,orB,u,v]⟩

theorem constant_law : ConstantLaw := by
  intro n t d i s hn hi pairs a b ha hb
  have u : Watched t (Dates a b) a := ⟨ha,by simp [eqB,lit,Dates,orB,sameN]⟩
  have v : Watched t (Dates a b) b := ⟨hb,by simp [eqB,lit,Dates,orB,sameN]⟩
  exact Eq.symm (((scope_law _ _ _ _ _ _ _ hn u hi).mp (pairs _ _ ha hb)).1 b v)

private theorem flat {n t d i s} (hn : 3≤n) (ht : 3≤t) (hi : i<n)
    (p : Trap n t d i s) : Constant t allOn s (s zero) :=
  fun k h => constant_law n t d i s hn hi (pair_law n t d i s ht p)
    k zero h.1 (show 0<t by omega)

private theorem apart {n t d i s} (hn : 3≤n) (ht : 3≤t) (hi : i<n)
    (p : Trap n t d i s) : ¬ Opposite n t allOn d i (s zero) := by
  intro x
  have day : Watched t allOn zero := ⟨show 0<t by omega,rfl⟩
  exact p.2 ((scope_law n t allOn zero d i s hn day hi).mpr ⟨flat hn ht hi p,x⟩)

theorem rival_law : RivalLaw := by
  intro n t d i s a j r hn ht hi p ha v
  obtain ⟨hj,ne,pr,comp⟩ := v
  have eq := flat hn ht hi p
  obtain ⟨k,hk,nk,_⟩ := third ht a a
  have z := (trace_law n t (Skip a) k i s j r hn ⟨hk,skip nk⟩ hi hj ne).mp comp
  rw [show s k=s zero from eq k ⟨hk,rfl⟩] at z
  obtain ⟨e,_,reverse⟩ := z
  refine ⟨e,?_,reverse⟩
  by_cases same : r a=s zero
  · exact same
  · have eqj : j=Turn n (s zero) i := e
    subst j
    exfalso
    apply apart hn ht hi p
    refine ⟨r,pr,?_⟩
    intro l hl
    by_cases m : l=a
    · subst l
      change r a = notB (s zero)
      revert same
      cases r a <;> cases s zero <;> decide
    · exact reverse _ ⟨hl.1,skip m⟩

theorem shape_law : ShapeLaw := by
  intro n t d i s hn ht hi
  constructor
  · intro p
    refine ⟨flat hn ht hi p,apart hn ht hi p,?_⟩
    intro a ha
    obtain ⟨j,hj,ne,r,pr,e⟩ := p.1 a ha
    obtain ⟨eq,z⟩ := rival_law n t d i s a j r hn ht hi p ha ⟨hj,ne,pr,e⟩
    exact ⟨r,(show j=Turn n (s zero) i from eq) ▸ pr,z⟩
  · rintro ⟨f,b,v⟩
    constructor
    · intro a ha
      obtain ⟨r,pr,_,op⟩ := v a ha
      obtain ⟨hj,ne,e⟩ := hidden_law n (s zero) i hn hi
      refine ⟨_,hj,ne,r,pr,?_⟩
      intro l hl
      rw [show s l=s zero from f l ⟨hl.1,rfl⟩,show r l=notB (s zero) from op _ hl]
      exact e
    · intro all
      have day : Watched t allOn zero := ⟨show 0<t from Nat.lt_of_lt_of_le (by decide : 0<3) ht,rfl⟩
      exact b (((scope_law n t allOn zero d i s hn day hi).mp all).2)

private theorem spike_at (t a : Nat) (h : a<t) : Shop t one (Spike a) :=
  Or.inl ⟨rfl,a,h,fun _ => rfl⟩

private theorem true_input (t : Nat) : Shop t zero allOn :=
  Or.inr ⟨show 0≠1 by decide,fun _ => rfl⟩

theorem admit_law : AdmitLaw := by
  intro t j ht
  by_cases e : j=one
  · subst j;exact ⟨Spike zero,spike_at _ _ ht⟩
  · exact ⟨allOn,Or.inr ⟨e,fun _ => rfl⟩⟩

private theorem forward {n : Nat} (hn : 3≤n) : Turn n lit zero = one := by
  simp [Turn,lit,choose,successor,zero,one,testLT,show 1<n by omega]

private theorem example_row {n t : Nat} (hn : 3≤n) {a : Nat} (ha : a<t) :
    Rival n t (Skip a) (Shop t) zero allOn one (Spike a) := by
  have h : 0<n := by omega
  obtain ⟨hj,ne,e⟩ := hidden_law n lit zero hn h
  rw [forward hn] at hj ne e
  refine ⟨hj,ne,spike_at _ _ ha,?_⟩
  intro k hk
  have d := skipped hk
  have v : Spike a k=notB lit := by simp [Spike,notB,lit,sameN,Ne.symm d]
  rw [v]
  exact e

theorem construction_law : ConstructionLaw := by
  intro n t hn ht
  refine ⟨true_input _,⟨fun a ha => rival_alt (example_row hn ha),?_⟩,
    fun a ha => ⟨a,ha,example_row hn ha⟩⟩
  intro y
  have k : 0<t := by change 2≤t at ht;omega
  have x := ((scope_law n t allOn zero (Shop t) zero allOn hn ⟨k,rfl⟩
     (show 0<n by change 3≤n at hn;omega)).mp y).2
  obtain ⟨r,pr,e⟩ := x
  change Shop t (Turn n lit zero) r at pr
  rw [forward hn] at pr
  rcases pr with ⟨_,a,ha,v⟩|⟨ne,_⟩
  · have hi : r a=true := Eq.trans (v a) (by simp [Spike,sameN])
    have lo : r a=false := e a ⟨ha,rfl⟩
    exact Bool.noConfusion (hi.symm.trans lo)
  · exact ne rfl

theorem exact_law : ExactLaw := by
  intro n t m hn ht
  constructor
  · rintro ⟨i,s,ids,rs,d,_,_,p,f⟩
    exact panel_law n t m d i s ids rs p f
  · intro h
    have hi : 0<n := by change 3≤n at hn;omega
    refine ⟨zero,allOn,(fun _ => one),Spike,Shop t,hi,true_input _,?_,
      (construction_law _ _ hn ht).2.1.2⟩
    intro a ha
    exact ⟨a,Nat.lt_of_lt_of_le ha h,example_row hn ha⟩

theorem two_law : TwoLaw := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro k hk
    change k<2 at hk
    apply (reader_law _ _ _ _ _ (Nat.le_refl 3) (show 0<3 by decide)).mpr
    have e : k=0 ∨ k=1 := by omega
    rcases e with rfl|rfl <;> rfl
  · exact break_law _ _ _ _ _ zero one _ (Nat.le_refl 3)
      (show 0<3 by decide) ⟨show 0<2 by decide,rfl⟩ ⟨show 1<2 by decide,rfl⟩
      (show true≠false by decide)
  · intro s
    exact Bool.noConfusion (show false=true from s.1 one ⟨show 1<2 by decide,rfl⟩)

theorem different_law : DifferentLaw := by
  intro n t hn ht ok
  have ha : 0<t := by change 2≤t at ht;omega
  have hb : 1<t := by change 2≤t at ht;omega
  have hi : 1<n := by change 3≤n at hn;omega
  exact break_law n t (Dates zero one) one (Spike zero) zero one (Shop t)
    hn hi ⟨ha,rfl⟩ ⟨hb,rfl⟩ (show true≠false by decide)
    (ok _ _ hi (spike_at t zero ha))

end Exceptions
