import Partner

/-! A fixed exceptional receipt and a private clockwise or counterclockwise
    choice per shipment. Only the linked labels at watched times survive. -/
namespace Dispatch
open RunNames Retired Keep Roof Fingerprint Partner

abbrev Scope := Nat → Seen → Prop
def allScope (p : Scope → Prop) := ∀ d,p d
def allOn : Seen := fun _ => true
def patch (s : Seen) (k : Nat) (b : Bool) : Seen := fun i => if i=k then b else s i
def follows : Nat → Seen → Seen → Bool → Bool
  | 0,_,_,_ => true
  | k+1,w,s,b => follows k w s b && (!w k || decide (s k = b))
def ways : Nat → (Seen → Bool) → Nat
  | 0,f => mark (f empty)
  | k+1,f => ways k (fun s => f (patch s k true)) + ways k (fun s => f (patch s k false))

def Watched : Nat → Seen → Nat → Prop :=
fun t w k => both (ltN k t) (eqB (w k) lit)

def Constant : Nat → Seen → Seen → Bool → Prop :=
fun t w s b => allN (fun k => implies (Watched t w k) (eqB (s k) b))

def Compatible : Nat → Nat → Seen → Nat → Seen → Nat → Seen → Prop :=
fun n t w i s j r => allN (fun k => implies (Watched t w k)
  (LooksSame (Around n (s k)) i (Around n (r k)) j))

def Alternative : Nat → Nat → Seen → Scope → Nat → Seen → Prop :=
fun n t w d i s => someN (fun j => both (ltN j n) (both (neN i j)
  (someSeen (fun r => both (d j r) (Compatible n t w i s j r)))))

def Free : Scope :=
fun _ _ => eqN zero zero

def Held : Scope :=
fun _ s => allN (fun k => eqB (s k) (s zero))

def Opposite : Nat → Nat → Seen → Scope → Nat → Bool → Prop :=
fun n t w d i b => someSeen (fun r => both (d (Turn n b i) r)
  (Constant t w r (notB b)))

def Survives : Nat → Seen → Seen → Bool :=
fun t w s => orB (follows t w s lit) (follows t w s off)

def Remaining : Nat → Seen → Nat :=
fun t w => ways t (Survives t w)

def Outside : Nat → Seen → Nat :=
fun t w => count t (fun k => notB (w k))

def Reversible : Nat → Scope → Prop :=
fun n d => allN (fun i => allN (fun j => allSeen (fun s =>
  implies (ltN i n) (implies (ltN j n) (implies (d i s)
    (d j (fun l => notB (s l))))))))

def Phases : Seen → Scope :=
fun q _ s => either (allN (fun k => eqB (s k) (q k)))
  (allN (fun k => eqB (s k) (notB (q k))))

def EdgeLaw : Prop :=
allN (fun n => allN (fun i => allN (fun j => allB (fun b => allB (fun c =>
  implies (leN three n) (implies (ltN i n) (implies (ltN j n) (implies (neN i j)
    (iffP (LooksSame (Around n b) i (Around n c) j)
      (both (eqN j (Turn n b i)) (eqB c (notB b))))))))))))

def TraceLaw : Prop :=
allN (fun n => allN (fun t => allSeen (fun w => allN (fun k =>
  allN (fun i => allSeen (fun s => allN (fun j => allSeen (fun r =>
    implies (leN three n) (implies (Watched t w k)
      (implies (ltN i n) (implies (ltN j n) (implies (neN i j)
        (iffP (Compatible n t w i s j r)
          (both (eqN j (Turn n (s k) i))
            (both (Constant t w s (s k)) (Constant t w r (notB (s k))))))))))))))))))

def ScopeLaw : Prop :=
allN (fun n => allN (fun t => allSeen (fun w => allN (fun k =>
  allScope (fun d => allN (fun i => allSeen (fun s =>
    implies (leN three n) (implies (Watched t w k) (implies (ltN i n)
      (iffP (Alternative n t w d i s)
        (both (Constant t w s (s k)) (Opposite n t w d i (s k)))))))))))))

def BlankLaw : Prop :=
allN (fun n => allN (fun t => allSeen (fun w => allScope (fun d =>
  allN (fun i => allSeen (fun s =>
    implies (allN (fun k => deny (Watched t w k)))
      (iffP (Alternative n t w d i s)
        (someN (fun j => both (ltN j n) (both (neN i j) (someSeen (d j))))))))))))

def HeldLaw : Prop :=
allN (fun n => allN (fun t => allSeen (fun w => allN (fun i => allSeen (fun s =>
  implies (leN three n) (implies (ltN i n)
    (implies (Held i s) (Alternative n t w Held i s))))))))

def VoteLaw : Prop :=
allN (fun t => allSeen (fun w => allSeen (fun s => allB (fun b =>
  iffP (eqB (follows t w s b) lit) (Constant t w s b)))))

def ReaderLaw : Prop :=
allN (fun n => allN (fun t => allSeen (fun w => allN (fun i => allSeen (fun s =>
  implies (leN three n) (implies (ltN i n)
    (iffP (Alternative n t w Free i s) (eqB (Survives t w s) lit))))))))

def BreakLaw : Prop :=
allN (fun n => allN (fun t => allSeen (fun w => allN (fun i => allSeen (fun s =>
  allN (fun k => allN (fun l => allScope (fun d =>
    implies (leN three n) (implies (ltN i n) (implies (Watched t w k)
      (implies (Watched t w l) (implies (deny (eqB (s k) (s l)))
        (deny (Alternative n t w d i s))))))))))))))

def AllLaw : Prop :=
allN (fun t => eqN (ways t (fun _ => lit)) (power t))

def SideLaw : Prop :=
allN (fun t => allSeen (fun w => allB (fun b =>
  eqN (ways t (fun s => follows t w s b)) (power (Outside t w)))))

def SplitLaw : Prop :=
allN (fun t => allSeen (fun w => eqN (addN (Outside t w) (count t w)) t))

def CountLaw : Prop :=
allN (fun t => allSeen (fun w =>
  eqN (Remaining t w)
    (choose (sameN (count t w) zero) (power t) (double (power (Outside t w))))))

def FullLaw : Prop :=
allN (fun t => eqN (Remaining (successor t) allOn) two)

def OneLaw : Prop :=
allN (fun t => allSeen (fun w => implies (eqN (count t w) one)
  (eqN (Remaining t w) (power t))))

def MirrorLaw : Prop :=
allN (fun n => allN (fun t => allSeen (fun w => allN (fun i => allSeen (fun s => allScope (fun d =>
  implies (leN three n) (implies (ltN i n) (implies (d i s) (implies (Reversible n d)
    (iffP (Alternative n t w d i s) (eqB (Survives t w s) lit)))))))))))

def PhaseLaw : Prop :=
allN (fun n => allSeen (fun q => Reversible n (Phases q)))

private theorem target {n i : Nat} (hi : i<n) (b : Bool) :
    Drop (Around n b) i (Turn n b i) := by simp [Drop,Around,testLT,sameN,andB,eqB,lit,hi]

private theorem turn_distinct {n i : Nat} (hn : 3≤n) (hi : i<n) {b c : Bool}
    (e : Turn n b i=Turn n c i) : b=c := by
  have a : Turn n true i=(if i+1<n then i+1 else 0) ∧
      Turn n false i=(if i=0 then n-1 else i-1) := by
    by_cases z : i=0 <;> by_cases h : i+1<n <;>
      simp [Turn,choose,sameN,testLT,successor,zero,one,subN,z,h]
  cases b <;> cases c <;> try rfl
  all_goals
    rw [a.1,a.2] at e
    split at e <;> split at e <;> omega

theorem edge_law : EdgeLaw := by
  intro n i j b c hn hi hj h
  constructor
  · intro e
    have y := (collision_law _ _ _ _ h e _ (target hi b)).1
    refine ⟨Eq.symm y,?_⟩
    have diff : b≠c := by
      intro f
      subst c
      exact h (visible_law _ _ _ _ hn hi hj e)
    change c=notB b
    cases b <;> cases c <;> first | rfl | contradiction
  · rintro ⟨jv,cv⟩
    change j=Turn n b i at jv
    change c=notB b at cv
    subst j;subst c
    exact (hidden_law n b i hn hi).2.2

theorem trace_law : TraceLaw := by
  intro n t w k i s j r hn hk hi hj ne
  constructor
  · intro e
    have a := (edge_law n i j _ _ hn hi hj ne).mp (e k hk)
    have fixed : Constant t w s (s k) := by
      intro l hl
      have z := (edge_law n i j _ _ hn hi hj ne).mp (e l hl)
      exact turn_distinct hn hi ((Eq.symm z.1).trans a.1)
    refine ⟨a.1,fixed,?_⟩
    intro l hl
    have z := (edge_law n i j _ _ hn hi hj ne).mp (e l hl)
    exact Eq.trans z.2 (congrArg notB (fixed l hl))
  · rintro ⟨a,b,c⟩ l hl
    apply (edge_law _ _ _ _ _ hn hi hj ne).mpr
    have f : s l=s k := b l hl
    rw [f]
    exact ⟨a,c l hl⟩

theorem scope_law : ScopeLaw := by
  intro n t w k d i s hn hk hi
  constructor
  · rintro ⟨j,hj,ne,r,q,e⟩
    obtain ⟨a,b,c⟩ := (trace_law n t w k i s j r hn hk hi hj ne).mp e
    change j=Turn n (s k) i at a
    subst j
    exact ⟨b,r,q,c⟩
  · rintro ⟨b,r,q,c⟩
    obtain ⟨hj,ne,_⟩ := hidden_law n (s k) i hn hi
    exact ⟨_,hj,ne,r,q,(trace_law n t w k i s _ r hn hk hi hj ne).mpr ⟨rfl,b,c⟩⟩

theorem blank_law : BlankLaw := by
  intro n t w d i s absent
  constructor
  · rintro ⟨j,hj,ne,r,q,_⟩
    exact ⟨j,hj,ne,r,q⟩
  · rintro ⟨j,hj,ne,r,q⟩
    exact ⟨j,hj,ne,r,q,fun k e => (absent k e).elim⟩

theorem held_law : HeldLaw := by
  intro n t w i s hn hi a
  obtain ⟨hj,ne,e⟩ := hidden_law n (s zero) i hn hi
  refine ⟨_,hj,ne,(fun _ => notB (s zero)),(fun _ => rfl),?_⟩
  intro k _
  rw [show s k=s zero from a k]
  exact e

theorem vote_law : VoteLaw := by
  intro t w s b
  change follows t w s b=true ↔ ∀ k,Watched t w k → s k=b
  induction t with
  | zero =>
    exact ⟨fun _ k h => (Nat.not_lt_zero _ h.1).elim,fun _ => rfl⟩
  | succ t ih =>
    rw [follows,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨a,e⟩ k ⟨h,l⟩
      change k<t+1 at h
      by_cases f : k=t
      · subst k
        have p : w t=true := l
        rw [p] at e
        exact of_decide_eq_true e
      · exact a k ⟨show k<t by omega,l⟩
    · intro f
      refine ⟨fun k h => f k ⟨Nat.lt_succ_of_lt h.1,h.2⟩,?_⟩
      cases h : w t
      · rfl
      · have e := f t ⟨Nat.lt_succ_self _,h⟩
        simp [e]

private theorem uniform (t : Nat) (w s : Seen) :
    Survives t w s=true ↔ ∃ b,Constant t w s b := by
  unfold Survives orB
  rw [Bool.or_eq_true]
  constructor
  · rintro (h|h)
    · exact ⟨lit,(vote_law _ _ _ _).mp h⟩
    · exact ⟨off,(vote_law _ _ _ _).mp h⟩
  · rintro ⟨b,e⟩
    cases b
    · exact Or.inr ((vote_law _ _ _ _).mpr e)
    · exact Or.inl ((vote_law _ _ _ _).mpr e)

theorem mirror_law : MirrorLaw := by
  intro n t w i s d hn hi a policy
  constructor
  · intro x
    apply (uniform t w s).mpr
    by_cases obs : ∃ k, Watched t w k
    · obtain ⟨k,h⟩ := obs
      exact ⟨_,((scope_law n t w k d i s hn h hi).mp x).1⟩
    · exact ⟨lit,fun k h => (obs ⟨k,h⟩).elim⟩
  · intro v
    obtain ⟨b,e⟩ := (uniform t w s).mp v
    obtain ⟨hj,ne,z⟩ := hidden_law n b i hn hi
    refine ⟨_,hj,ne,_,policy i _ s hi hj a,?_⟩
    intro k hk
    change LooksSame (Around n (s k)) i (Around n (notB (s k))) (Turn n b i)
    rw [show s k=b from e k hk]
    exact z

theorem reader_law : ReaderLaw := by
  intro n t w i s hn hi
  exact mirror_law n t w i s Free hn hi rfl (fun _ _ _ _ _ _ => rfl)

theorem break_law : BreakLaw := by
  intro n t w i s k l d hn hi hk hl diff other
  exact diff (Eq.symm (((scope_law n t w k d i s hn hk hi).mp other).1 l hl))

theorem phase_law : PhaseLaw := by
  intro n q i j s _ _ permitted
  rcases permitted with z|z
  · exact Or.inr fun k => congrArg notB (z k)
  · refine Or.inl fun k => ?_
    change notB (s k)=q k
    rw [show s k=notB (q k) from z k]
    cases q k <;> rfl

private theorem pow_step (t : Nat) : power (t+1)=power t + power t := by
  unfold power
  rw [Nat.pow_succ]
  omega

theorem all_law : AllLaw := by
  intro t
  change ways t (fun _ => true) = power t
  induction t with
  | zero => rfl
  | succ t ih => rw [ways,ih,pow_step]

private theorem vacant (t : Nat) : ways t (fun _ => false)=0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [ways,ih]

private theorem ways_equal {f g : Seen → Bool} (e : ∀ s, f s=g s) (t : Nat) :
    ways t f=ways t g := by
  rw [funext e]

private theorem unchanged (t : Nat) (w s : Seen) (b y : Bool) :
    follows t w (patch s t y) b=follows t w s b := by
  have bound : ∀ k,Watched t w k → patch s t y k=s k := by
    intro k a
    have l : k<t := a.1
    simp [patch,Nat.ne_of_lt l]
  apply Bool.eq_iff_iff.mpr
  change eqB (follows t w (patch s t y) b) lit ↔ eqB (follows t w s b) lit
  constructor
  · intro e
    apply (vote_law _ _ _ _).mpr
    intro k h
    exact (bound k h).symm.trans ((vote_law _ _ _ _).mp e k h)
  · intro e
    apply (vote_law _ _ _ _).mpr
    intro k h
    exact (bound k h).trans ((vote_law _ _ _ _).mp e k h)

private theorem slice (t : Nat) (w : Seen) (b y : Bool) :
    ways t (fun s => follows (t+1) w (patch s t y) b) =
      (if w t=true ∧ y≠b then 0 else ways t (fun s => follows t w s b)) := by
  split
  · next e =>
      rw [← vacant t]
      apply ways_equal
      intro s
      rw [follows,unchanged]
      simp [e.1,e.2,patch]
  · next e =>
      apply ways_equal
      intro s
      rw [follows,unchanged]
      cases z : w t
      · simp
      · have d : y=b := by by_cases a : y=b; exact a;exact (e ⟨z,a⟩).elim
        simp [patch,d]

theorem side_law : SideLaw := by
  intro t w b
  change ways t (fun s => follows t w s b)=power (count t (fun k => notB (w k)))
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [ways,slice,slice,count,ih]
    cases w t <;> cases b <;> simp [notB,pow_step]

theorem split_law : SplitLaw := by
  intro t w
  change count t (fun k => notB (w k)) + count t w=t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [count,count]
    unfold notB at ih
    cases w t <;> simp [notB] <;> omega

private theorem partition (t : Nat) (f g : Seen → Bool) :
    ways t (fun s => f s || g s)+ways t (fun s => f s && g s)=ways t f+ways t g := by
  induction t generalizing f g with
  | zero => simp only [ways];cases f empty <;> cases g empty <;> rfl
  | succ t ih =>
    rw [ways,ways,ways,ways]
    have a := ih (fun s => f (patch s t true)) (fun s => g (patch s t true))
    have b := ih (fun s => f (patch s t false)) (fun s => g (patch s t false))
    omega

private theorem visible (t : Nat) (w : Seen) :
    count t w≠0 ↔ ∃ k, Watched t w k := by
  induction t with
  | zero =>
    exact ⟨fun e => (e rfl).elim,fun ⟨_,h⟩ => (Nat.not_lt_zero _ h.1).elim⟩
  | succ t ih =>
    rw [count]
    constructor
    · intro h
      by_cases e : w t=true
      · exact ⟨t,Nat.lt_succ_self _,e⟩
      · obtain ⟨k,hk,d⟩ := ih.mp (by simpa [e] using h)
        exact ⟨k,Nat.lt_succ_of_lt hk,d⟩
    · rintro ⟨k,hk,d⟩
      change k<t+1 at hk
      by_cases e : k=t
      · subst k
        simp [show w t=true from d]
      · have b := ih.mpr ⟨k,show k<t by omega,d⟩
        omega

theorem count_law : CountLaw := by
  intro t w
  by_cases e : count t w=0
  · have a : ∀ s,Survives t w s=true := by
      intro s
      apply (uniform t w s).mpr
      exact ⟨true,fun k h => ((visible t w).mpr ⟨k,h⟩ e).elim⟩
    have q : Remaining t w=power t :=
      (ways_equal (f:=Survives t w) (g:=fun _ => true) a t).trans (all_law t)
    simp [eqN,sameN,e,choose,zero,q]
  · obtain ⟨k,h⟩ := (visible t w).mp e
    have a : ∀ s,(follows t w s lit && follows t w s off)=false := by
      intro s
      have f : (follows t w s lit && follows t w s off)≠true := by
        intro z
        rw [Bool.and_eq_true] at z
        obtain ⟨l,r⟩ := z
        have x : s k=true := (vote_law t w s lit).mp l k h
        have y : s k=false := (vote_law t w s off).mp r k h
        exact Bool.noConfusion (x.symm.trans y)
      exact Bool.eq_false_iff.mpr f
    have p := partition t (fun s => follows t w s lit) (fun s => follows t w s off)
    rw [ways_equal (g:=fun _ => false) a t,vacant,Nat.add_zero] at p
    have q : Remaining t w = double (power (Outside t w)) :=
      p.trans (by
        have u : ways t (fun s => follows t w s lit)=power (Outside t w) := side_law _ _ _
        have v : ways t (fun s => follows t w s off)=power (Outside t w) := side_law _ _ _
        rw [u,v]
        rfl)
    simp [eqN,sameN,e,choose,zero,q]

private theorem all_count (t : Nat) : count t allOn=t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [count,ih]
    rfl

theorem full_law : FullLaw := by
  intro t
  have a : Outside (t+1) allOn + count (t+1) allOn =t+1 := split_law _ _
  rw [all_count] at a
  have z : Outside (t+1) allOn=0 := by omega
  have e : Remaining (t+1) allOn=choose (sameN (count (t+1) allOn) zero) (power (t+1))
      (double (power (Outside (t+1) allOn))) := count_law _ _
  rw [all_count,z] at e
  exact e

theorem one_law : OneLaw := by
  intro t w h
  change count t w=1 at h
  have a : Outside t w+count t w=t := split_law _ _
  have b : Remaining t w=choose (sameN (count t w) zero) (power t)
      (double (power (Outside t w))) := count_law _ _
  rw [h] at b
  change Remaining t w=power t
  have e : power t=power (Outside t w+1) := congrArg power (by omega)
  exact b.trans ((pow_step _).symm.trans e.symm)

end Dispatch
