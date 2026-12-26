import Dispatch

/-! A reviewer compares labels two dates at a time. Every admitted run
    must be compared, including competing explanations of the first run. -/
namespace Calendar
open RunNames Retired Keep Roof Fingerprint Partner Dispatch

def Dates : Nat → Nat → Seen :=
fun a b k => orB (sameN k a) (sameN k b)

def Protected : Nat → Nat → Seen → Scope → Prop :=
fun n t w d => allN (fun i => allSeen (fun s =>
  implies (ltN i n) (implies (d i s) (Alternative n t w d i s))))

def FitsDates : Nat → Nat → (Nat → Nat) → (Nat → Nat) → Prop :=
fun t m f g => allN (fun k => implies (ltN k m)
  (both (ltN (f k) t) (ltN (g k) t)))

def Checked : Nat → Nat → Nat → (Nat → Nat) → (Nat → Nat) → Scope → Prop :=
fun n t m f g d => allN (fun k => implies (ltN k m)
  (Protected n t (Dates (f k) (g k)) d))

def Enough : Nat → Nat → Nat → (Nat → Nat) → (Nat → Nat) → Prop :=
fun n t m f g => allScope (fun d => implies (Checked n t m f g d)
  (Protected n t allOn d))

def Quiet : Nat → (Nat → Nat) → (Nat → Nat) → Seen → Prop :=
fun m f g q => allN (fun k => implies (ltN k m) (eqB (q (f k)) (q (g k))))

def Level : Nat → Seen → Prop :=
fun t q => allN (fun a => allN (fun b =>
  implies (ltN a t) (implies (ltN b t) (eqB (q a) (q b)))))

def Joined : Nat → Nat → (Nat → Nat) → (Nat → Nat) → Prop :=
fun t m f g => allSeen (fun q => implies (Quiet m f g q) (Level t q))

def Across : Nat → Seen → Prop :=
fun t q => someN (fun a => someN (fun b =>
  both (ltN a t) (both (ltN b t) (deny (eqB (q a) (q b))))))

def Glue : Nat → Nat → Nat → Nat → Nat :=
fun t a b x => choose (sameN x t)
  (choose (sameN b t) (least a (subN t one)) b)
  (choose (sameN x b) (choose (sameN a t) b a) x)

def CoversDates : Nat → (Nat → Nat) → Prop :=
fun t h => both (allN (fun x => implies (ltN x (successor t)) (ltN (h x) t)))
  (allN (fun y => implies (ltN y t) (someN (fun x => both (ltN x (successor t)) (eqN (h x) y)))))

def Center : Nat → Nat :=
fun _ => zero

def Spoke : Nat → Nat → Nat :=
fun t k => least (successor k) (subN t one)

def Available : Nat → Nat → Nat → Prop :=
fun n t m => someMap (fun f => someMap (fun g => both (FitsDates t m f g) (Enough n t m f g)))

def RestrictLaw : Prop :=
allN (fun n => allN (fun t => allN (fun m => allMap (fun f => allMap (fun g => allScope (fun d =>
  implies (Protected n t allOn d) (Checked n t m f g d)))))))

def LocalLaw : Prop :=
allN (fun n => allN (fun t => allN (fun m => allMap (fun f => allMap (fun g => allScope (fun d =>
  implies (leN three n) (implies (FitsDates t m f g) (implies (Checked n t m f g d)
    (allN (fun i => allSeen (fun s => implies (ltN i n) (implies (d i s) (Quiet m f g s)))))))))))))

def PhaseTestLaw : Prop :=
allN (fun n => allN (fun t => allN (fun m => allMap (fun f => allMap (fun g => allSeen (fun q =>
  implies (leN three n) (implies (FitsDates t m f g)
    (iffP (Checked n t m f g (Phases q)) (Quiet m f g q)))))))))

def EscalateLaw : Prop :=
allN (fun n => allN (fun t => allN (fun m => allMap (fun f => allMap (fun g =>
  implies (leN three n) (implies (leN two t) (implies (FitsDates t m f g)
    (implies (Joined t m f g) (Enough n t m f g)))))))))

def WitnessLaw : Prop :=
allN (fun n => allN (fun t => allN (fun m => allMap (fun f => allMap (fun g => allSeen (fun q =>
  implies (leN three n) (implies (FitsDates t m f g) (implies (Quiet m f g q) (implies (Across t q)
    (both (Checked n t m f g (Phases q)) (deny (Protected n t allOn (Phases q)))))))))))))

def NetworkLaw : Prop :=
allN (fun n => allN (fun t => allN (fun m => allMap (fun f => allMap (fun g =>
  implies (leN three n) (implies (leN two t) (implies (FitsDates t m f g)
    (iffP (Enough n t m f g) (Joined t m f g)))))))))

def GlueLaw : Prop :=
allN (fun t => allN (fun a => allN (fun b =>
  implies (ltN zero t) (implies (ltN a (successor t)) (implies (ltN b (successor t))
    (both (eqN (Glue t a b a) (Glue t a b b)) (CoversDates t (Glue t a b))))))))

def ShortLaw : Prop :=
allN (fun t => allN (fun m => allMap (fun f => allMap (fun g =>
  implies (ltN (successor m) t) (implies (FitsDates t m f g)
    (someSeen (fun q => both (Quiet m f g q) (Across t q))))))))

def BudgetLaw : Prop :=
allN (fun n => allN (fun t => allN (fun m => allMap (fun f => allMap (fun g =>
  implies (leN three n) (implies (leN two t) (implies (FitsDates t m f g)
    (implies (Enough n t m f g) (leN t (successor m))))))))))

def StarLaw : Prop :=
allN (fun t => allN (fun m => implies (leN two t) (implies (leN t (successor m))
  (both (FitsDates t m Center (Spoke t)) (Joined t m Center (Spoke t))))))

def PriceLaw : Prop :=
allN (fun n => allN (fun t => allN (fun m =>
  implies (leN three n) (implies (leN two t)
    (iffP (Available n t m) (leN t (successor m)))))))

private theorem left {a b t : Nat} (h : a<t) : Watched t (Dates a b) a :=
  ⟨h,by simp [Dates,orB,sameN,eqB,lit]⟩

private theorem right {a b t : Nat} (h : b<t) : Watched t (Dates a b) b :=
  ⟨h,by simp [Dates,orB,sameN,eqB,lit]⟩

private theorem pick {a b k t : Nat} (h : Watched t (Dates a b) k) : k=a ∨ k=b := by
  have e := h.2
  simpa [eqB,Dates,orB,sameN,lit] using e

theorem restrict_law : RestrictLaw := by
  intro n t m f g d a k _ i s hi u
  obtain ⟨j,hj,ne,r,v,c⟩ := a i s hi u
  exact ⟨j,hj,ne,r,v,fun l h => c _ ⟨h.1,rfl⟩⟩

theorem local_law : LocalLaw := by
  intro n t m f g d hn fit c i s hi p k hk
  obtain ⟨a,b⟩ := fit k hk
  have e := c k hk i s hi p
  have x := (scope_law n t _ (f k) d i s hn (left a) hi).mp e
  exact Eq.symm (x.1 _ (right b))

private theorem first_phase {q : Seen} (i : Nat) : Phases q i q :=
  Or.inl (fun _ => rfl)

theorem phase_test_law : PhaseTestLaw := by
  intro n t m f g q hn fit
  have hi : 0<n := by change 3≤n at hn;omega
  constructor
  · intro c
    exact local_law n t m f g _ hn fit c 0 _ hi (first_phase _)
  · intro e k hk i s h v
    apply (mirror_law n t _ i s _ hn h v (phase_law n q)).mpr
    have eq : s (f k)=s (g k) := by
      rcases v with z|z
      · exact Eq.trans (z _) (Eq.trans (e _ hk) (Eq.symm (z _)))
      · exact Eq.trans (z _) (Eq.trans (congrArg notB (e _ hk)) (Eq.symm (z _)))
    have flat : Constant t (Dates (f k) (g k)) s (s (f k)) := by
      intro l hl
      rcases pick hl with a|b
      · subst l;rfl
      · subst l;exact eq.symm
    have x := (vote_law t _ s _).mpr flat
    change follows t _ s (s (f k))=true at x
    change Survives _ _ _ =true
    unfold Survives orB
    rw [Bool.or_eq_true]
    cases z : s (f k)
    · rw [z] at x;exact Or.inr x
    · rw [z] at x;exact Or.inl x

private theorem tested {t m : Nat} {f g : Nat → Nat}
    (ht : 2≤t) (e : Joined t m f g) : 0<m := by
  by_cases u : 0<m
  · exact u
  · have z : Quiet m f g (Retired.singleton 0) := by
      intro k l
      change k<m at l
      omega
    have bad : true=false := e _ z 0 1 (show 0<t by omega) (show 1<t by omega)
    contradiction

theorem escalate_law : EscalateLaw := by
  intro n t m f g hn ht fit net d c i s hi p
  have k := tested ht net
  have a := (fit 0 k).1
  have full : ∀ x v, x<n → d x v → Level t v :=
    fun x v hx e => net v (local_law _ _ _ _ _ _ hn fit c x v hx e)
  obtain ⟨j,hj,ne,r,u,comp⟩ := c 0 k i s hi p
  refine ⟨j,hj,ne,r,u,?_⟩
  intro l hl
  have e : s l=s (f 0) := full i s hi p l (f 0) hl.1 a
  have z : r l=r (f 0) := full j r hj u l (f 0) hl.1 a
  rw [e,z]
  exact comp _ (left a)

theorem witness_law : WitnessLaw := by
  intro n t m f g q hn fit quiet cut
  obtain ⟨a,b,ha,hb,ne⟩ := cut
  have hi : 0<n := by change 3≤n at hn;omega
  refine ⟨(phase_test_law _ _ _ _ _ _ hn fit).mpr quiet,?_⟩
  intro h
  exact break_law n t allOn 0 q a b _ hn hi ⟨ha,rfl⟩ ⟨hb,rfl⟩ ne
    (h 0 q hi (first_phase _))

theorem network_law : NetworkLaw := by
  intro n t m f g hn ht fit
  refine ⟨?_,escalate_law _ _ _ _ _ hn ht fit⟩
  intro enough q quiet a b ha hb
  have hi : 0<n := by change 3≤n at hn;omega
  have ok := enough (Phases q) ((phase_test_law _ _ _ _ _ _ hn fit).mpr quiet)
  have e := ok 0 q hi (first_phase 0)
  exact Eq.symm (((scope_law n t allOn a (Phases q) 0 q hn ⟨ha,rfl⟩ hi).mp e).1 b ⟨hb,rfl⟩)

private theorem fold_eq (t a b x : Nat) :
    Glue t a b x =
      if x=t then (if b=t then min a (t-1) else b)
      else if x=b then (if a=t then b else a) else x := by
  by_cases z : x=t <;> by_cases y : b=t <;> by_cases w : x=b <;>
    by_cases v : a=t <;> simp_all [Glue,sameN,choose,least,subN,one]

theorem glue_law : GlueLaw := by
  intro t a b h ha hb
  change 0<t at h
  change a<t+1 at ha
  change b<t+1 at hb
  refine ⟨?_,?_,?_⟩
  · change Glue _ _ _ _=Glue _ _ _ _
    rw [fold_eq,fold_eq]
    split <;> split <;> repeat first | omega | split
  · intro x u
    change x<t+1 at u
    change Glue _ _ _ _<t
    rw [fold_eq]
    repeat first | omega | split
  · intro y hy
    change y<t at hy
    by_cases e : y=b
    · refine ⟨t,Nat.lt_succ_self _,?_⟩
      change Glue t a b t=y
      rw [fold_eq]
      simp [show b≠t by omega,e]
    · refine ⟨y,show y<t+1 by omega,?_⟩
      change Glue t a b y=y
      rw [fold_eq]
      simp [e,show y≠t by omega]

theorem short_law : ShortLaw := by
  intro t m
  induction m generalizing t with
  | zero =>
    intro f g h _
    change 0+1<t at h
    refine ⟨Retired.singleton 0,?_,0,1,show 0<t by omega,h,?_⟩
    · intro k hk
      exact (Nat.not_lt_zero _ hk).elim
    · exact Bool.noConfusion
  | succ m ih =>
    intro f g short fit
    cases t with
    | zero => exact (Nat.not_lt_zero _ short).elim
    | succ t =>
      change m+1+1<t+1 at short
      let v := Glue t (f m) (g m)
      have last := fit m (Nat.lt_succ_self _)
      obtain ⟨joined,into,onto⟩ := glue_law t (f m) (g m) (show 0<t by omega) last.1 last.2
      have e : FitsDates t m (fun k => v (f k)) (fun k => v (g k)) := by
        intro k hk
        have endpoints := fit k (Nat.lt_succ_of_lt hk)
        exact ⟨into _ endpoints.1,into _ endpoints.2⟩
      obtain ⟨q,quiet,a,b,ha,hb,diff⟩ :=
        ih t _ _ (show m+1<t by omega) e
      obtain ⟨x,hx,ax⟩ := onto _ ha
      obtain ⟨y,hy,byy⟩ := onto _ hb
      refine ⟨fun z => q (v z),?_,x,y,hx,hy,?_⟩
      · intro k hk
        change k<m+1 at hk
        by_cases a : k=m
        · subst k
          exact congrArg q joined
        · exact quiet k (show k<m by omega)
      · change q (Glue _ _ _ x) ≠ q (Glue _ _ _ y)
        rw [show Glue t (f m) (g m) x=a from ax,show Glue t (f m) (g m) y=b from byy]
        exact diff

theorem budget_law : BudgetLaw := by
  intro n t m f g hn ht fit ok
  have net := (network_law _ _ _ _ _ hn ht fit).mp ok
  change t≤m+1
  by_cases e : m+1<t
  · obtain ⟨q,c,a,b,x,y,d⟩ := short_law _ _ _ _ e fit
    exact (d (net q c a b x y)).elim
  · omega

theorem star_law : StarLaw := by
  intro t m ht h
  change 2≤t at ht
  change t≤m+1 at h
  constructor
  · intro k _
    change 0<t ∧ min (k+1) (t-1)<t
    omega
  · intro q calm
    have root : ∀ k,k<t → q 0=q k := by
      intro k hk
      cases k with
      | zero => rfl
      | succ k =>
        have v := calm k (show k<m by omega)
        change q 0=q (min (k+1) (t-1)) at v
        rw [Nat.min_eq_left (by omega)] at v
        exact v
    exact fun a b u v => Eq.trans (Eq.symm (root _ u)) (root _ v)

theorem price_law : PriceLaw := by
  intro n t m hn ht
  constructor
  · rintro ⟨f,g,v,h⟩
    exact budget_law _ _ _ _ _ hn ht v h
  · intro h
    obtain ⟨v,e⟩ := star_law t m ht h
    exact ⟨Center,Spoke t,v,escalate_law _ _ _ _ _ hn ht v e⟩

end Calendar
