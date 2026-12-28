import ClosingRule
import TwoReaders
import AfterTheVote

/-! One whole case at a time. The last possible change is gap t+1.
N is the observation date and n is the number of old gaps in the ring job. -/
noncomputable section
namespace OneQuiet
open Pattern

def capacity := TwoEnds.capacity
def legal := Flow.Law
def present := TwoEnds.present
def best := ClosingRule.optimum
def stops := ClosingRule.stops
def earliest := First.first
def paceFirst := PaceCut.First
def counted := Units.counted
def safe := AfterTheVote.Always
def tomorrow := AfterTheVote.Next
def allW (p : Rates → Prop) := ∀ w, p w
def someW (p : Rates → Prop) := ∃ w, p w
def allN (p : Nat → Prop) := ∀ n, p n
def allR (p : ℝ → Prop) := ∀ x, p x
def both (p q : Prop) := p ∧ q
def iffP (p q : Prop) := p ↔ q
def given (p q : Prop) := p → q
def deny (p : Prop) := ¬p
def eqN (i j : Nat) := i=j
def leN (i j : Nat) := i≤j
def step (n : Nat) := n+1
def leR (a b : ℝ) := a≤b
def zero := (0:ℝ)
def oneCase (D : Nat) := 1/(D:ℝ)
def onGrid (w : Rates) (N j D : Nat) := ∃ a : Nat, (D:ℝ)*w N j = a
def quietAt (w : Rates) (N : Nat) := w N 0
def snapshot (w : Rates) (D : Nat) := ∀ j, j≤16 → (D:ℝ)*w 16 j = if j=0 then 5 else 4
def wholeNext (w : Rates) (N D k : Nat) :=
  ∃ v, Reserve.same w v N ∧ counted v (N+1) D ∧ (D:ℝ)*v (N+1) 0 = k
def room (t N : Nat) := 2^(t-N)+1
def singleRow (w : Rates) (N j D : Nat) :=
  (D:ℝ) * (Pattern.size j:ℝ) * w N j = 1
def stock (w : Rates) (N D p : Nat) :=
  ∀ j, j≤N → (↑(2^p:Nat):ℝ) ≤ (D:ℝ)*w N j
def canChange (w : Rates) (N D p : Nat) :=
  ∃ v, Reserve.same w v N ∧ counted v (N+p+1) D ∧ 0 < v (N+p+1) (N+p+1)
def follows (w v : Rates) (N D k : Nat) :=
  Reserve.same w v N ∧ counted v (N+1) D ∧ (D:ℝ)*v (N+1) 0 = k
def fits (t N k p : Nat) := 2^p + 1 ≤ k ∧ k + 2^p ≤ room t N

def SharpLaw : Prop :=
  allN (fun t => both
    (someW (fun w => present w t (capacity t)))
    (allW (fun w => allN (fun D => given (present w t D) (leN (capacity t) D)))))

def OptimumLaw : Prop :=
  allN (fun n => allW (fun w => allN (fun t => allN (fun D =>
    iffP (best n w t D) (both (earliest n (step t))
      (both (present w t D) (eqN D (capacity t))))))))

def PaceLaw : Prop :=
  allN (fun n => allN (fun h =>
    iffP (earliest n h) (paceFirst (step n) h)))

def DirectLaw : Prop :=
  both (someW (fun w => best 16 w 18 (capacity 18)))
    (allW (fun w => allN (fun t => allN (fun D =>
      given (best 16 w t D) (both (eqN (step t) 19)
        (both (eqN D (capacity 18)) (both (stops w 19) (snapshot w D))))))))

def StopLaw : Prop :=
  allN (fun n => allW (fun w => allN (fun t => allN (fun D =>
    given (best n w t D) (stops w (step t))))))

def StartLaw : Prop :=
  allW (fun w => given (legal w) (allR (fun x =>
    iffP (safe w 0 x) (leR x zero))))

def FloorLaw : Prop :=
  allN (fun n => allW (fun w => allN (fun t => allN (fun D =>
    given (best n w t D) (allN (fun N => given (leN 1 N) (allR (fun x =>
      iffP (safe w N x) (leR x (oneCase D))))))))))

def RangeLaw : Prop :=
  allN (fun n => allW (fun w => allN (fun t => allN (fun D =>
    given (best n w t D) (allN (fun N => given (leN 1 N) (allR (fun y =>
      iffP (tomorrow w N y) (both (leR (oneCase D) y) (leR y (quietAt w N)))))))))))

def GridLaw : Prop :=
  allW (fun w => given (legal w) (allN (fun N => allN (fun D =>
    given (counted w N D) (allN (fun j => given (leN j (step N))
      (iffP (counted w (step N) D) (onGrid w (step N) j D))))))))

def WholeLaw : Prop :=
  allN (fun n => allW (fun w => allN (fun t => allN (fun D =>
    given (best n w t D) (allN (fun N => given (both (leN 1 N) (leN N t))
      (allN (fun k => iffP (wholeNext w N D k)
        (both (leN 1 k) (leN k (room t N)))))))))))

def FiveLaw : Prop :=
  allW (fun w => given (best 16 w 18 (capacity 18)) (allN (fun k =>
    iffP (wholeNext w 16 (capacity 18) k) (both (leN 1 k) (leN k 5)))))

def DriftLaw : Prop :=
  someW (fun w => both (legal w) (both (deny (counted w 1 3))
    (both (allN (fun j => given (leN j 2) (singleRow w 2 j 3)))
      (both (onGrid w 2 0 3) (deny (counted w 2 3))))))

def RowLaw : Prop :=
  someW (fun w => both (legal w) (both (counted w 1 2)
    (both (singleRow w 2 2 2) (deny (counted w 2 2)))))

def ReachLaw : Prop :=
  allW (fun w => given (legal w) (allN (fun N => allN (fun D =>
    given (counted w N D) (allN (fun p =>
      iffP (canChange w N D p) (stock w N D p)))))))

def BranchLaw : Prop :=
  allN (fun n => allW (fun w => allN (fun t => allN (fun D =>
    given (best n w t D) (allN (fun N => given (both (leN 1 N) (leN N t))
      (allW (fun v => allN (fun k => given (follows w v N D k)
        (allN (fun p => iffP (canChange v (step N) D p) (fits t N k p))))))))))))

def MiddleLaw : Prop :=
  allW (fun w => given (best 16 w 18 (capacity 18))
    (allW (fun v => allN (fun k => given (follows w v 16 (capacity 18) k)
      (iffP (canChange v 17 (capacity 18) 1) (eqN k 3))))))

theorem sharp_law : SharpLaw := by
  intro t
  exact ⟨TwoEnds.sharp t, fun _ _ p => TwoEnds.minimum p⟩

theorem optimum_law : OptimumLaw := by
  intro n w t D
  exact ClosingRule.optimal_iff

theorem pace_law : PaceLaw := by
  intro n h
  have p (j : Nat) : First.worksAt n j ↔ n+1 < j ∧ PaceCut.Visible j :=
    TwoReaders.joint_law n j
  constructor
  · rintro ⟨works, first⟩
    obtain ⟨roomH,v⟩ := (p h).mp works
    exact ⟨roomH,v,fun j u q => first j ((p j).mpr ⟨u,q⟩)⟩
  · rintro ⟨roomH,v,first⟩
    refine ⟨(p h).mpr ⟨roomH,v⟩, ?_⟩
    intro j works
    exact first j ((p j).mp works).1 ((p j).mp works).2

theorem direct_law : DirectLaw := by
  exact ClosingRule.directly

theorem stop_law : StopLaw := by
  intro n w t D opt
  exact ClosingRule.ends opt

theorem start_law : StartLaw := by
  intro w law x
  have a : safe w 0 x ↔ ∃ j, j ≤ 0 ∧ x + w 0 j ≤ w 0 0 := AfterTheVote.quiet_law w law 0 x
  change _ ↔ x ≤ 0
  rw [a]
  simp

theorem gap {n w t D} (o : ClosingRule.optimum n w t D) {N : Nat} (pos : 1 ≤ N) :
    w N 0 - w N 1 = oneCase D := by
  have l := (ClosingRule.terminal o).1
  have roomH := First.room (ClosingRule.earliest o).1
  have eq : w (t+1) 0 - w (t+1) 1 = oneCase D := by
    rw [Endpoints.at_first (ClosingRule.terminal o) (show 1 ≤ t by omega),
        (Endpoints.tight (ClosingRule.terminal o)).1]
    simp [Endpoints.amount, oneCase, ClosingRule.same_size o]
  exact (Flow.invariant l (by decide : 0 ≤ 1) le_rfl pos).trans
    ((Flow.invariant l (by decide : 0 ≤ 1) le_rfl (show 1 ≤ t+1 by omega)).symm.trans eq)

theorem floor_law : FloorLaw := by
  intro n w t D o N pos x
  have l := (ClosingRule.terminal o).1
  constructor
  · intro H
    let b := max N (t+1)
    have price : w b 0 = oneCase D := ClosingRule.permanent o (le_max_right _ _)
    exact (show x ≤ w b 0 from H w ⟨l,fun _ _ _ _ => rfl⟩ b (le_max_left _ _)).trans_eq price
  · intro bound
    apply (AfterTheVote.quiet_law w l N x).mpr
    refine ⟨1,pos,?_⟩
    change x + w N 1 ≤ w N 0
    exact le_sub_iff_add_le.mp (le_trans (show x ≤ oneCase D from bound) (gap o pos).ge)

theorem range_law : RangeLaw := by
  intro n w t D o N pos y
  have l := (ClosingRule.terminal o).1
  have E (x : ℝ) : safe w N x ↔ x ≤ oneCase D := floor_law n w t D o N pos x
  have H : tomorrow w N y ↔ y ≤ w N 0 ∧ ∀ j, j ≤ N → w N 0 - y ≤ w N j :=
    AfterTheVote.range_law w l N y
  constructor
  · intro h
    obtain ⟨v,agree,a⟩ := h
    have q := (E (oneCase D)).mpr le_rfl v agree (N+1) (Nat.le_succ N)
    exact ⟨le_trans q (le_of_eq a), (H.mp ⟨v,agree,a⟩).1⟩
  · rintro ⟨lo,hi⟩
    refine H.mpr ⟨hi,fun j hj => ?_⟩
    have q := (AfterTheVote.quiet_law w l N (w N 0 - w N j)).mpr
      ⟨j,hj,le_of_eq (sub_add_cancel _ _)⟩
    exact sub_le_comm.mp ((E _).mp q |>.trans lo)

theorem recover {D : Nat} {x y z : ℝ} (s : z=x+y) (p : 0 ≤ y)
    (old : ∃ a : Nat, (D:ℝ)*z=a) (known : ∃ b : Nat, (D:ℝ)*x=b) :
    ∃ c : Nat, (D:ℝ)*y=c := by
  obtain ⟨a,ha⟩ := old
  obtain ⟨b,hb⟩ := known
  rw [s,mul_add,hb] at ha
  have nonneg := mul_nonneg (Nat.cast_nonneg (α:=ℝ) D) p
  have ba : b ≤ a := by exact_mod_cast (show (b:ℝ) ≤ a by linarith)
  exact ⟨a-b, by rw [Nat.cast_sub ba]; linarith⟩

/-- One new whole count propagates through the common withdrawal. -/
theorem grid_law : GridLaw := by
  intro w law N D old j hj
  change Units.counted w (N+1) D ↔ onGrid w (N+1) j D
  have l : Flow.Law w := law
  change j ≤ N+1 at hj
  constructor
  · exact fun v => v.2 j hj
  intro one
  have pay : onGrid w (N+1) (N+1) D := by
    by_cases e : j=N+1
    · subst j
      exact one
    have b : j≤N := by omega
    exact recover (Flow.split l N j b) (l.nonneg _ _ le_rfl) (old.2 j b) one
  refine ⟨old.1, fun r hr => ?_⟩
  rcases Nat.eq_or_lt_of_le hr with e|lt
  · subst r
    exact pay
  have b : r≤N := by omega
  have s := (Flow.split l N r b).trans (add_comm _ _)
  exact recover s (l.nonneg _ _ hr) (old.2 r b) pay

theorem copies {n w t D} (o : ClosingRule.optimum n w t D)
    {N : Nat} (nt : N≤t) (j : Nat) (l : j≤N) :
    (D:ℝ)*w N j = ↑(2^(t-N):Nat) + if j=0 then 1 else 0 := by
  have e : Single.population N (2^(t-N)) = TwoEnds.capacity t := by
    rw [Single.population,← pow_add,Nat.add_sub_of_le nt,TwoEnds.capacity]
  rw [ClosingRule.same_size o, Endpoints.earlier_plan (ClosingRule.terminal o) nt l, ← e]
  exact Single.cases_at N _ 0 j (Nat.zero_le _) rfl

theorem grid_before {n w t D} (o : ClosingRule.optimum n w t D)
    {N : Nat} (nt : N≤t) : counted w N D := by
  refine ⟨o.1.2.2.1.1,fun j l => ?_⟩
  refine ⟨2^(t-N)+(if j=0 then 1 else 0),?_⟩
  rw [copies o nt j l]
  split <;> simp

theorem whole_law : WholeLaw := by
  rintro n w t D o N ⟨pos,nt⟩ k
  have grid := grid_before o nt
  have dp : (0:ℝ)<D := Nat.cast_pos.mpr grid.1
  have p : (D:ℝ)*oneCase D=1 := mul_one_div_cancel dp.ne'
  have q : (D:ℝ)*w N 0=↑(room t N) := by
    rw [copies o nt 0 (by omega)]
    simp only [room, Nat.cast_add, Nat.cast_one, ite_true]
  have next : tomorrow w N ((k:ℝ)/D) ↔ 1≤k ∧ k≤room t N := by
    have recN : tomorrow w N ((k:ℝ)/D) ↔ oneCase D ≤ (k:ℝ)/D ∧ (k:ℝ)/D ≤ w N 0 :=
      range_law n w t D o N pos _
    rw [recN, ← mul_le_mul_iff_right₀ dp, ← mul_le_mul_iff_right₀ (a:=(D:ℝ))
      (b:=((k:ℝ)/D)) dp, p, q, mul_div_cancel₀ _ dp.ne']
    norm_cast
  constructor
  · rintro ⟨v,agree,_,y⟩
    apply next.mp
    exact ⟨v,agree,(eq_div_iff dp.ne').mpr ((mul_comm _ _).trans y)⟩
  rintro ⟨lo,hi⟩
  obtain ⟨v,a,y⟩ := next.mpr ⟨lo,hi⟩
  change v (N+1) 0=(k:ℝ)/D at y
  have amount : (D:ℝ)*v (N+1) 0=k := by rw [y,mul_div_cancel₀ _ dp.ne']
  have past : counted v N D := by
    refine ⟨grid.1,fun j hj => ?_⟩
    rw [a.2 N le_rfl j hj]
    exact grid.2 j hj
  exact ⟨v,a,(grid_law v a.1 N D past 0 (Nat.zero_le _)).mpr ⟨k,amount⟩,amount⟩

theorem five_law : FiveLaw := by
  intro w o k
  exact whole_law 16 w 18 _ o 16 ⟨by unfold leN;decide,by unfold leN;decide⟩ k

/-- Even all three whole row totals can hide a fractional history
if the previous step was not counted on the same grid. -/
theorem drift_law : DriftLaw := by
  let base : Rates := fun n _ => Flow.fair n
  let w := Reserve.once base 1 (1/6)
  have allow : Reserve.available base 1 (1/6) := by
    refine ⟨by norm_num,fun j _ => ?_⟩
    norm_num [base, Flow.fair]
  refine ⟨w,(Reserve.once_law Flow.fair_law allow).1, ?_, ?_, ?_, ?_⟩
  · intro old
    obtain ⟨a,e⟩ := old.2 0 (by decide)
    have f : (2:ℝ)*a = 3 := by rw [← e]; norm_num [w,base,Reserve.once,Flow.fair]
    have g : 2*a = 3 := by exact_mod_cast f
    omega
  · intro j hj
    change j ≤ 2 at hj
    have e : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases e with e|e|e <;> subst j <;>
      norm_num [singleRow,Pattern.size,w,base,Reserve.once,Flow.fair]
  · exact ⟨1,by norm_num [w,base,Reserve.once,Flow.fair]⟩
  · intro all
    obtain ⟨a,e⟩ := all.2 2 (by decide)
    have f : (2:ℝ)*a = 1 := by rw [← e]; norm_num [w,Reserve.once]
    have g : 2*a = 1 := by exact_mod_cast f
    omega

theorem row_law : RowLaw := by
  refine ⟨(fun n _ => Flow.fair n), Flow.fair_law, ?_, ?_, ?_⟩
  · exact ⟨by decide, fun _ _ => ⟨1,by norm_num [Flow.fair]⟩⟩
  · norm_num [singleRow,Pattern.size,Flow.fair]
  · intro all
    obtain ⟨a,e⟩ := all.2 2 (by decide)
    have f : (2:ℝ)*a = 1 := by rw [← e]; norm_num [Flow.fair]
    have g : 2*a = 1 := by exact_mod_cast f
    omega

/-- To keep a change possible p+1 gaps away, each old history needs
2^p cases. The forward construction spends half that stock each time. -/
theorem take_units {w N D} (law : Flow.Law w) (g : counted w N D)
    (p : Nat) (s : stock w N D p) :
    ∃ v, Reserve.same w v N ∧ counted v (N+1) D ∧
      (D:ℝ)*v (N+1) (N+1) = ↑(2^p:Nat) := by
  have dp : (0:ℝ)<D := Nat.cast_pos.mpr g.1
  let d : ℝ := ↑(2^p:Nat) / (D:ℝ)
  have avail : Reserve.available w N d := by
    refine ⟨by unfold d; positivity,fun j hj => ?_⟩
    exact (div_le_iff₀ dp).mpr ((s j hj).trans_eq (mul_comm _ _))
  let v := Reserve.once w N d
  have a : Reserve.same w v N := Reserve.once_law law avail
  have y : (D:ℝ)*v (N+1) (N+1) = ↑(2^p:Nat) := by
    have E : v (N+1) (N+1) = d := by simp [v,Reserve.once]
    rw [E]
    exact mul_div_cancel₀ _ dp.ne'
  have old : counted v N D := by
    refine ⟨g.1,fun j hj => ?_⟩
    rw [a.2 N le_rfl j hj]
    exact g.2 j hj
  exact ⟨v,a,(grid_law v a.1 N D old (N+1) le_rfl).mpr ⟨_,y⟩,y⟩

theorem earlier_grid {w D H} (law : Flow.Law w) (g : counted w H D)
    {N : Nat} (l : N ≤ H) : counted w N D := by
  induction l with
  | refl => exact g
  | @step h nh ih =>
    apply ih
    refine ⟨g.1,fun r rh => ?_⟩
    obtain ⟨a,A⟩ := g.2 r (Nat.le_succ_of_le rh)
    obtain ⟨b,B⟩ := g.2 (h+1) le_rfl
    exact ⟨a+b,by rw [Flow.split law h r rh,mul_add,A,B,Nat.cast_add]⟩

theorem reach_law : ReachLaw := by
  intro w law N D g p
  induction p generalizing w N with
  | zero =>
    constructor
    · rintro ⟨v,a,u,active⟩ j hj
      have plus := Flow.split a.1 N j hj
      rw [a.2 N le_rfl j hj] at plus
      obtain ⟨k,hk⟩ := u.2 (N+1) le_rfl
      have dp : (0:ℝ)<D := Nat.cast_pos.mpr g.1
      have hp : 0 < (k:ℝ) := hk ▸ mul_pos dp active
      have h1 : 1 ≤ k := Nat.cast_pos.mp hp
      have h2 : (↑(2^0:Nat):ℝ) ≤ (k:ℝ) := Nat.cast_le.mpr h1
      have hn := mul_nonneg dp.le (a.1.nonneg (N+1) j (Nat.le_succ_of_le hj))
      rw [plus,mul_add,hk]
      exact h2.trans (le_add_of_nonneg_left hn)
    · intro s
      obtain ⟨v,a,u,y⟩ := take_units law g 0 s
      have dp : (0:ℝ)<D := Nat.cast_pos.mpr g.1
      have pos : 0 < (D:ℝ)*v (N+1) (N+1) := y.symm ▸ Nat.cast_pos.mpr (by decide)
      exact ⟨v,a,u,pos_of_mul_pos_right pos dp.le⟩
  | succ p ih =>
    have twice : (↑(2^(p+1):Nat):ℝ) = ↑(2^p:Nat) + (↑(2^p:Nat):ℝ) := by
      rw [pow_succ, mul_two, Nat.cast_add]
    constructor
    · rintro ⟨v,a,u,active⟩ j hj
      have first := earlier_grid a.1 u (show N+1 ≤ N+p.succ+1 by omega)
      have reach : canChange v (N+1) D p := by
        unfold canChange
        rw [show N+1+p = N+p.succ by omega]
        exact ⟨v,⟨a.1,fun _ _ _ _ => rfl⟩,u,active⟩
      have s := (ih v a.1 (N+1) first).mp reach
      rw [← a.2 N le_rfl j hj, Flow.split a.1 N j hj, mul_add, twice]
      exact add_le_add (s j (Nat.le_succ_of_le hj)) (s _ le_rfl)
    · intro s
      have half : stock w N D p := by
        intro j hj
        have h := s j hj
        rw [twice] at h
        exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans h
      obtain ⟨v,a,u,y⟩ := take_units law g p half
      have rest : stock v (N+1) D p := by
        intro j hj
        rcases Nat.eq_or_lt_of_le hj with e|e
        · subst j
          exact y.ge
        have jn : j ≤ N := by omega
        have h := s j jn
        rw [twice,← a.2 N le_rfl j jn,Flow.split a.1 N j jn,mul_add,y] at h
        exact le_of_add_le_add_right h
      obtain ⟨z,b,q,h⟩ := (ih v a.1 (N+1) u).mpr rest
      have before : Reserve.same w z N := by
        refine ⟨b.1,fun t ht j hj => ?_⟩
        exact (b.2 t (by omega) j hj).trans (a.2 t ht j hj)
      rw [show N+1+p = N+p.succ by omega] at q h
      exact ⟨z,before,q,h⟩

theorem branch_law : BranchLaw := by
  rintro n w t D o N ⟨pos,nt⟩ v k ⟨a,g,amount⟩ p
  have old (j : Nat) (hj : j≤N) :
      (D:ℝ)*v (N+1) j + (D:ℝ)*v (N+1) (N+1) =
        ↑(2^(t-N):Nat) + if j=0 then 1 else 0 := by
    rw [← mul_add, ← Flow.split a.1 N j hj,a.2 N le_rfl j hj]
    exact copies o nt j hj
  have old0 := old 0 (Nat.zero_le _)
  rw [ite_eq_left rfl, amount] at old0
  have newRow : (k:ℝ) + (D:ℝ)*v (N+1) (N+1) = ↑(room t N) := by
    simpa only [room,Nat.cast_add,Nat.cast_one] using old0
  have kept (j : Nat) (hj : j≤N) (ne : j≠0) :
      (D:ℝ)*v (N+1) j + 1 = (k:ℝ) := by
    have h := old j hj
    rw [ite_eq_right ne] at h
    linarith
  have reach : canChange v (N+1) D p ↔ stock v (N+1) D p :=
    reach_law v a.1 (N+1) D g p
  change canChange v (N+1) D p ↔ 2^p+1 ≤ k ∧ k+2^p ≤ room t N
  rw [reach]
  constructor
  · intro h
    have lo := h 1 (by omega)
    have hi := h (N+1) le_rfl
    have K := kept 1 pos (by decide)
    constructor
    · exact Nat.cast_le (α:=ℝ) |>.mp (by rw [Nat.cast_add,Nat.cast_one,← K]; exact add_le_add_left lo _)
    · exact Nat.cast_le (α:=ℝ) |>.mp (by rw [Nat.cast_add,← newRow]; exact add_le_add_right hi _)
  · rintro ⟨lo,hi⟩ j hj
    have l := (Nat.cast_le (α:=ℝ)).mpr lo
    have b := (Nat.cast_le (α:=ℝ)).mpr hi
    rw [Nat.cast_add,Nat.cast_one] at l
    rw [Nat.cast_add] at b
    by_cases top : j = N+1
    · subst j
      linarith
    by_cases z : j=0
    · subst j
      rw [amount]
      linarith
    have K := kept j (by omega) z
    linarith

theorem middle_law : MiddleLaw := by
  intro w o v k a
  have r : canChange v 17 (capacity 18) 1 ↔ fits 18 16 k 1 :=
    branch_law 16 w 18 _ o 16 ⟨by unfold leN; decide, by unfold leN; decide⟩ v k a 1
  change canChange v 17 (capacity 18) 1 ↔ k=3
  rw [r]
  norm_num [fits,room]
  omega

end OneQuiet
