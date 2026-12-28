import SecondPeak

/-! Determine when a second report with a different scale can fit the same observations. -/
namespace OneMoreBit
open RunNames LineItems BlindTables SecondPeak

def eight : Nat := 8
def thirtySeven : Nat := 37
def fiftyOne : Nat := 51
def fill (n : Nat) : Row := List.replicate n 2

def Fits : Row → Row → Row → Nat → Nat → Prop :=
fun r s v h j => both (Origin r s v) (Ridge v h j)

def Feasible : Nat → Nat → Nat → Prop :=
fun h j m => someRow (fun r => someRow (fun s => someRow (fun v =>
  both (Fits r s v h j) (eqN (timesAll r) m))))

def Face : Nat → Nat → Nat → Nat → Nat → Prop :=
fun h j m c p => both (leN two c)
  (both (eqN h (Crown m c p)) (eqN h (addN j (Step m p))))

def Shape : Nat → Nat → Nat → Nat → Prop :=
fun h j m a => both (ltN zero m)
 (either (both (eqN a two) (both (eqN h (times m two)) (eqN j zero)))
  (either (someN (fun c => both (eqN a (Span c zero)) (Face h j m c zero)))
          (someN (fun d => both (eqN a (Span d one)) (Face h j m d one)))))

def Options : Nat → Nat → Nat → Prop :=
fun h j m => someN (fun a => Shape h j m a)

def Overlap : Nat → Nat → Prop :=
fun c d => both (leN two c)
  (both (leN two d) (eqN (times two (times c c)) (times d (successor d))))

def Tie : Nat → Nat → Prop :=
fun h j => someN (fun m => someN (fun n =>
    both (ltN n m) (both (Feasible h j m) (Feasible h j n))))

def Criterion : Nat → Nat → Prop :=
fun h j => someN (fun c => someN (fun d => someN (fun n =>
    both (Overlap c d) (both (ltN zero n)
      (both (eqN h (times (times n two) (times c c))) (eqN h (addN j (times n two))))))))

def Bridge : Nat → Nat → Nat → Nat → Nat → Nat → Prop :=
fun m n a b c d => both (Overlap c d)
   (both (eqN m (times n two)) (both (eqN a (Span c zero)) (eqN b (Span d one))))

def Spare : Nat → Row :=
fun a => push a (push two (push two blank))

def Mail : Row → Row → Row :=
fun r s => Sheet lit (timesAll r) s

def MatchSize : Row → Row → Row → Row → Row → Row → Prop :=
fun r s v t u w => both (Origin r s v) (both (Origin t u w)
  (both (ltN (timesAll t) (timesAll r))
    (both (Ridge w (high v) (below v (high v))) (eqN (Drawers r s) (Drawers t u)))))

def MatchAll : Row → Row → Row → Row → Row → Row → Prop :=
fun r s v t u w => both (MatchSize r s v t u w) (SameWindow v w)

def Small : Row → Nat :=
fun r => minus (mass r) (total r)

def Edge : Nat → Nat :=
fun c => addN (times eight c) three

def FillFactor : Nat → Nat → Nat :=
fun c d => minus (times two c) d

def River : Nat → Row :=
fun c => push two (push (Span c zero) (push (Span c zero) blank))

def Hill : Nat → Nat → Row :=
fun c d => push (FillFactor c d) (push (FillFactor c d) (push (Span d one) blank))

def Stone : Row :=
push four blank

def SouthRow : Row :=
push two (push two (push two (push three (push eleven blank))))

def EastRow : Row :=
Spare sixteen

def SmallPair : Nat → Prop :=
fun n => someRow (fun r => someRow (fun s => someRow (fun v =>
    someRow (fun t => someRow (fun u => someRow (fun w =>
      both (MatchSize r s v t u w) (eqN (Drawers r s) n)))))))

def FullPair : Nat → Prop :=
fun n => someRow (fun r => someRow (fun s => someRow (fun v =>
    someRow (fun t => someRow (fun u => someRow (fun w =>
      both (MatchAll r s v t u w) (eqN (Drawers r s) n)))))))

def FirstNext : Nat → Nat → Nat :=
fun c d => successor (addN (times three c) (times two d))

def OtherNext : Nat → Nat → Nat :=
fun c d => successor (addN (times four c) (times three d))

def Entire : Nat → Nat → Nat → Prop :=
fun h j m => allN (fun n => someRow (fun r => someRow (fun s => someRow (fun v =>
  both (Fits r s v h j) (both (eqN (timesAll r) m) (ltN n (Drawers r s)))))))

def WestFill : Nat → Nat → Nat :=
fun c d => addN (minus d c) two

def Lime : Nat → Nat → Row :=
fun c d => push (Span c zero) (push (WestFill c d) (push (WestFill c d) blank))

def Plum : Nat → Row :=
fun d => Spare (Span d one)

def LowEdge : Nat → Nat :=
fun d => addN (times four d) five

def OnePart : Row :=
push two blank

def Delta : Nat → Nat → Nat :=
fun h j => minus h j

def Band : Nat → Nat → Nat → Nat → Prop :=
fun h m c p => both (leN (Crown m c p) h) (ltN h (Crown m (successor c) p))

def Brackets : Nat → Nat → Nat → Nat → Prop :=
fun h j c d => implies (ltN j h)
   (both (Band h (Delta h j) c zero)
    (implies (eqN h (addN j (times (ratio (Delta h j) two) two)))
       (Band h (ratio (Delta h j) two) d one)))

def SquareOK : Nat → Nat → Nat → Bool :=
fun h j c => andB (atLeast h (successor j))
  (andB (atLeast c two) (sameN h (Crown (Delta h j) c zero)))

def TriangleOK : Nat → Nat → Nat → Bool :=
fun h j d => andB (atLeast h (successor j))
 (andB (sameN h (addN j (times (ratio (Delta h j) two) two)))
   (orB (sameN j zero)
     (andB (atLeast d two) (sameN h (Crown (ratio (Delta h j) two) d one)))))

def Allows : Nat → Nat → Nat → Nat → Nat → Prop :=
fun h j c d m => either
   (both (eqB (SquareOK h j c) lit) (eqN m (Delta h j)))
   (both (eqB (TriangleOK h j d) lit) (eqN m (ratio (Delta h j) two)))

def ObserverLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun v => allN (fun h => allN (fun j =>
  implies (Fits r s v h j) (Shape h j (timesAll r) (high s)))))))

def ReverseLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun v => allN (fun h => allN (fun j =>
  implies (Origin r s v) (implies (Shape h j (timesAll r) (high s)) (Ridge v h j)))))))

def RealizeLaw : Prop :=
allN (fun h => allN (fun j => allN (fun m => allN (fun a =>
  implies (Shape h j m a)
  (both (Fits (Partner m) (Spare a) (Mail (Partner m) (Spare a)) h j)
    (eqN (timesAll (Partner m)) m))))))

def ScaleMenuLaw : Prop :=
allN (fun h => allN (fun j => allN (fun m =>
  iffP (Feasible h j m) (Options h j m))))

def BridgeLaw : Prop :=
allN (fun h => allN (fun j => allN (fun m => allN (fun n => allN (fun a => allN (fun b =>
  implies (Shape h j m a) (implies (Shape h j n b)
   (implies (ltN n m) (someN (fun c => someN (fun d => Bridge m n a b c d)))))))))))

def TieLaw : Prop :=
allN (fun h => allN (fun j =>
  iffP (Tie h j) (Criterion h j)))

def FundamentalLaw : Prop :=
allN (fun c => allN (fun d =>
  implies (Overlap c d) (both (leN six c) (leN eight d))))

def SeparateLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun v => allRows (fun t => allRows (fun u => allRows (fun w => allN (fun h => allN (fun j =>
  implies (Fits r s v h j) (implies (Fits t u w h j)
   (implies (ltN (timesAll t) (timesAll r)) (deny (eqB (Twin v) (Twin w)))))))))))))

def SlipLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun v =>
  implies (Origin r s v) (eqN (total v) (mass s)))))

def WeightBoundLaw : Prop :=
allRows (fun s => allN (fun a =>
  implies (allN (fun x => implies (has x s) (leN two x)))
  (leN (addN (times two (total s)) (times (hits s a) (minus a two))) (mass s))))

def SmallEvenLaw : Prop :=
allRows (fun r => allRows (fun t =>
  implies (allN (fun x => implies (has x r) (leN two x)))
  (implies (allN (fun x => implies (has x t) (leN two x)))
    (implies (eqN (timesAll r) (times (timesAll t) two))
      (implies (ltN (Small r) three) (ltN (Small t) (Small r)))))))

def SharedLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun v => allRows (fun t => allRows (fun u => allRows (fun w => allN (fun c => allN (fun d =>
  implies (MatchSize r s v t u w)
   (implies (Bridge (timesAll r) (timesAll t) (high s) (high u) c d)
     (leN (addN (times four d) five) (Drawers r s)))))))))))

def FullLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun v => allRows (fun t => allRows (fun u => allRows (fun w => allN (fun c => allN (fun d =>
  implies (MatchAll r s v t u w)
   (implies (Bridge (timesAll r) (timesAll t) (high s) (high u) c d)
     (leN (Edge c) (Drawers r s)))))))))))

def SmallestLaw : Prop :=
allN (fun n =>
  implies (SmallPair n) (leN thirtySeven n))

def FullMinimumLaw : Prop :=
allN (fun n =>
  implies (FullPair n) (leN fiftyOne n))

def SmallHitLaw : Prop :=
SmallPair thirtySeven

def ConstructLaw : Prop :=
allN (fun c => allN (fun d =>
  implies (Overlap c d)
  (both (MatchAll Wings (River c) (Mail Wings (River c))
          Stone (Hill c d) (Mail Stone (Hill c d)))
    (eqN (Drawers Wings (River c)) (Edge c)))))

def SharpLaw : Prop :=
allN (fun c => allN (fun d =>
  implies (Overlap c d) (FullPair (Edge c))))

def FiftyOneLaw : Prop :=
FullPair fiftyOne

def RenewLaw : Prop :=
allN (fun c => allN (fun d =>
  implies (Overlap c d) (both (Overlap (FirstNext c d) (OtherNext c d))
   (both (ltN c (FirstNext c d)) (ltN d (OtherNext c d))))))

def LargerLaw : Prop :=
allN (fun n =>
  someN (fun c => someN (fun d => both (Overlap c d)
   (both (ltN n (Edge c)) (FullPair (Edge c))))))

def NoCapLaw : Prop :=
allN (fun h => allN (fun j => allN (fun m =>
  implies (Feasible h j m) (Entire h j m))))

def SmallReachLaw : Prop :=
allN (fun c => allN (fun d =>
  implies (Overlap c d)
  (both (MatchSize OnePart (Lime c d) (Mail OnePart (Lime c d))
         blank (Plum d) (Mail blank (Plum d)))
    (both (Bridge (timesAll OnePart) (timesAll blank) (high (Lime c d)) (high (Plum d)) c d)
      (eqN (Drawers OnePart (Lime c d)) (LowEdge d))))))

def LargeReachLaw : Prop :=
allN (fun c => allN (fun d =>
  implies (Overlap c d)
  (Bridge (timesAll Wings) (timesAll Stone) (high (River c)) (high (Hill c d)) c d)))

def LocateLaw : Prop :=
allN (fun h => allN (fun m => allN (fun c => allN (fun p => allN (fun x =>
  implies (ltN zero m) (implies (Band h m c p) (implies (eqN h (Crown m x p)) (eqN x c))))))))

def ReportLaw : Prop :=
allN (fun h => allN (fun j => allN (fun c => allN (fun d => allN (fun m =>
  implies (Brackets h j c d) (iffP (Feasible h j m) (Allows h j c d m)))))))

def AskLaw : Prop :=
allN (fun h => allN (fun j => allN (fun c => allN (fun d =>
  implies (Brackets h j c d)
   (iffP (Tie h j) (both (eqB (SquareOK h j c) lit) (eqB (TriangleOK h j d) lit)))))))

def DirectionLaw : Prop :=
allN (fun h => allN (fun j => allRows (fun r => allRows (fun s => allRows (fun v =>
  implies (Tie h j) (implies (Fits r s v h j)
    (both (iffP (eqB (Twin v) off) (eqN (timesAll r) (Delta h j)))
          (iffP (eqB (Twin v) lit) (eqN (timesAll r) (ratio (Delta h j) two))))))))))



private theorem first_aux (r : Row) (p : 0<r.length) : high r ∈ r := by
  induction r with
  | nil => simp at p
  | cons a t ih =>
    change max a (high t) ∈ a::t
    rw [Nat.max_def]
    split
    · cases t with
      | nil => simp [high] at *; omega
      | cons b s => exact List.mem_cons_of_mem _ (ih (by simp))
    · exact List.mem_cons_self

private theorem ready {r s v : Row} (o : Origin r s v) : Admits (timesAll r) s v := by
  have l : 3≤s.length := o.1.2.2.1
  exact ⟨(width_law _ _ o.1).2,show 0<s.length by omega,o.2⟩

private theorem max_ok {r s v : Row} (o : Origin r s v) : 2≤high s :=
  o.1.2.1 _ (first_aux s (ready o).2.1)

private theorem step_bound {m c p : Nat} (hp : p≤1) (hc : 2≤c) :
    Step m p≤Crown m c p := by
  have h := Nat.mul_le_mul hc (show 2≤c+p by omega)
  exact Nat.mul_le_mul_left _ (by change p+1≤c*(c+p);omega)

private theorem ridge_face {r s v : Row} {c p h j : Nat} (o : Origin r s v)
    (e : high s=Span c p) (hc : 2≤c) (hp : p≤1) :
    Ridge v h j ↔ Face h j (timesAll r) c p := by
  obtain ⟨⟨x,y⟩,_⟩ := peak_law _ _ _ c p (ready o) hc hp e
  have b := step_bound (m:=timesAll r) hp hc
  unfold eqN at x y
  unfold Ridge Face both eqN leN two addN
  rw [x] at y
  rw [x,y]
  unfold Shelf minus
  omega

theorem observer_law : ObserverLaw := by
  intro r s v h j obs
  obtain ⟨o,z⟩ := obs
  refine ⟨(ready o).1.1,?_⟩
  have g := max_ok o
  by_cases k : high s=2
  · left
    obtain ⟨x,y⟩ := flat_law _ _ _ (ready o) k
    exact ⟨k,Eq.trans (Eq.symm z.1) x,Eq.trans (Eq.symm z.2) y⟩
  right
  by_cases d : high s%2=1
  · let c := high s/2+1
    have x : high s=Span c 0 := by unfold c Span minus one addN;omega
    left
    exact ⟨c,x,(ridge_face o x (by unfold c;omega) (by decide)).mp z⟩
  · let c := high s/2
    have x : high s=Span c 1 := by unfold c Span minus one addN;omega
    right
    exact ⟨c,x,(ridge_face o x (by unfold c;omega) (by decide)).mp z⟩

theorem reverse_law : ReverseLaw := by
  intro r s v h j o sh
  rcases sh.2 with ⟨f,q,b⟩|⟨c,f,z⟩|⟨d,f,z⟩
  · unfold eqN at q b
    rw [q,b]
    exact flat_law _ _ _ (ready o) f
  · exact (ridge_face (c:=c) (p:=0) o f z.1 (by decide)).mpr z
  · exact (ridge_face (c:=d) (p:=1) o f z.1 (by decide)).mpr z

private theorem partner_ok {m : Nat} (hm : 0<m) :
    timesAll (Partner m)=m ∧ ∀ x∈Partner m, 2≤x := by
  unfold Partner chooseRow sameN one push blank
  by_cases t : m=1
  · subst m;simp [timesAll]
  · simp [t,timesAll];omega

private theorem factor_ok {h j m a : Nat} (x : Shape h j m a) : 2≤a := by
  rcases x.2 with ⟨e,_⟩ | ⟨c,e,t,_⟩ | ⟨c,e,t,_⟩
  · exact Nat.le_of_eq (Eq.symm e)
  all_goals simp only [eqN,Span,minus,addN,leN,two,one,zero] at * <;> omega

private theorem made {r s : Row} (ok : Valid r s) : Origin r s (Mail r s) :=
  ⟨ok,List.Perm.refl _⟩

theorem realize_law : RealizeLaw := by
  intro h j m a x
  obtain ⟨k,p⟩ := partner_ok (m:=m) x.1
  have e := factor_ok x
  have f : high (Spare a)=a := by
    exact Nat.max_eq_left e
  have z : Valid (Partner m) (Spare a) := by
    refine ⟨p,?_,Nat.le_refl 3,(by decide : oddN 3=true)⟩
    simp [Spare,push,blank,two,allN,has,implies,leN,e]
  have o := made z
  refine ⟨⟨o,reverse_law _ _ _ _ _ o ?_⟩,k⟩
  rw [k,f]
  exact x

theorem scale_menu_law : ScaleMenuLaw := by
  intro h j m
  constructor
  · rintro ⟨r,s,v,w,e⟩
    unfold eqN at e
    subst m
    exact ⟨high s,observer_law _ _ _ _ _ w⟩
  · rintro ⟨a,x⟩
    exact ⟨_,_,_,realize_law h j m a x⟩

private theorem shape_gap {h j m a : Nat} (w : Shape h j m a) :
    h=j+m ∨ h=j+2*m := by
  rcases w.2 with ⟨_,x,y⟩|⟨c,_,_,_,z⟩|⟨d,_,_,_,z⟩
  · change h=m*2 at x
    change j=0 at y
    omega
  · change h=j+m*1 at z
    omega
  · change h=j+m*2 at z
    omega

private theorem high_square {h j m a : Nat} (w : Shape h j m a) (q : h=j+m) :
    ∃ c, 2≤c ∧ a=Span c 0 ∧ h=m*(c*c) := by
  have p : 0<m := w.1
  rcases w.2 with ⟨_,x,y⟩|⟨c,e,k,f,_⟩|⟨d,_,_,_,z⟩
  · change h=m*2 at x
    change j=0 at y
    omega
  · exact ⟨c,k,e,f⟩
  · change h=j+m*2 at z
    omega

private theorem high_triangle {h j n b : Nat} (w : Shape h j n b) (q : h=j+2*n)
    (r : 0<j) : ∃ d, 2≤d ∧ b=Span d 1 ∧ h=n*(d*(d+1)) := by
  have p : 0<n := w.1
  rcases w.2 with ⟨_,_,y⟩|⟨c,_,_,_,z⟩|⟨d,e,k,f,_⟩
  · change j=0 at y
    omega
  · change h=j+n*1 at z
    omega
  · exact ⟨d,k,e,f⟩

private theorem align {h j m n a b : Nat} (x : Shape h j m a) (y : Shape h j n b) (p : n<m) :
    ∃ c d, Bridge m n a b c d ∧ h=m*(c*c) ∧ h=j+m := by
  have k := shape_gap x
  have l := shape_gap y
  have n0 : 0<n := y.1
  have e : m=n*2 := by omega
  have s : h=j+m := by omega
  obtain ⟨c,hc,ha,f⟩ := high_square x s
  have g := Nat.mul_le_mul_left m (Nat.mul_le_mul hc hc)
  have jp : 0<j := by omega
  obtain ⟨d,hd,hb,z⟩ := high_triangle y (by omega) jp
  have eq : n*(2*(c*c))=n*(d*(d+1)) := by rw [← Nat.mul_assoc,← e,← f,z]
  exact ⟨c,d,⟨⟨hc,hd,Nat.mul_left_cancel n0 eq⟩,e,ha,hb⟩,f,s⟩

theorem bridge_law : BridgeLaw := by
  intro h j m n a b x y p
  obtain ⟨c,d,f,_⟩ := align x y p
  exact ⟨c,d,f⟩

theorem tie_law : TieLaw := by
  intro h j
  constructor
  · rintro ⟨m,n,p,x,y⟩
    obtain ⟨a,e⟩ := (scale_menu_law h j m).mp x
    obtain ⟨b,f⟩ := (scale_menu_law h j n).mp y
    obtain ⟨c,d,⟨t,z,_⟩,l,r⟩ := align e f p
    unfold eqN at z
    subst m
    exact ⟨c,d,n,t,f.1,l,r⟩
  · rintro ⟨c,d,n,⟨hc,hd,t⟩,p,x,y⟩
    change 0<n at p
    change h=n*2*(c*c) at x
    change 2*(c*c)=d*(d+1) at t
    change h=j+n*2 at y
    have k : h=n*(d*(d+1)) := by rw [x,Nat.mul_assoc,t]
    refine ⟨n*2,n,(show n<n*2 by omega),(scale_menu_law h j _).mpr ?_,(scale_menu_law h j _).mpr ?_⟩
    · refine ⟨Span c 0,(show 0<n*2 by omega),Or.inr (Or.inl ⟨c,rfl,hc,x,?_⟩)⟩
      change h=j+n*2*1
      omega
    · exact ⟨Span d 1,p,Or.inr (Or.inr ⟨d,rfl,hd,k,y⟩)⟩

private theorem small_square {c d : Nat} (t : 2*(c*c)=d*(d+1)) (k : Nat)
    (l : k*(k+1)<2*(c*c)) (u : 2*(c*c)<(k+1)*(k+2)) : False := by
  by_cases a : d≤k
  · have g := Nat.mul_le_mul a (Nat.add_le_add_right a 1)
    omega
  · have g := Nat.mul_le_mul (show k+1≤d by omega) (show k+2≤d+1 by omega)
    omega

theorem fundamental_law : FundamentalLaw := by
  intro c d w
  obtain ⟨a,b,t⟩ := w
  change 2≤c at a
  change 2*(c*c)=d*(d+1) at t
  have f : 6≤c := by
    rcases (show c=2 ∨ c=3 ∨ c=4 ∨ c=5 ∨ 6≤c by omega) with rfl|rfl|rfl|rfl|g
    · exact False.elim (small_square t 2 (by decide) (by decide))
    · exact False.elim (small_square t 3 (by decide) (by decide))
    · exact False.elim (small_square t 5 (by decide) (by decide))
    · exact False.elim (small_square t 6 (by decide) (by decide))
    · exact g
  refine ⟨f,?_⟩
  change 8≤d
  by_cases u : 8≤d
  · exact u
  · have v := Nat.mul_le_mul f f
    have r := Nat.mul_le_mul (show d≤7 by omega) (show d+1≤8 by omega)
    omega

theorem separate_law : SeparateLaw := by
  intro r s v t u w h j x y p z
  have e : ReadScale v=timesAll r := Eq.symm (necessity_law r s v x.1).1
  have f : ReadScale w=timesAll t := Eq.symm (necessity_law t u w y.1).1
  obtain ⟨l,b⟩ := x.2
  obtain ⟨k,d⟩ := y.2
  unfold eqN at l b k d
  unfold eqB at z
  unfold ReadScale at e f
  rw [b,l,z] at e
  rw [d,k] at f
  exact Nat.ne_of_lt p (f.symm.trans e)

private theorem raw_length (m : Nat) (s : Row) :
    (Sheet lit m s).length=mass s := by
  induction s with
  | nil => rfl
  | cons a t ih =>
    change (Strip lit m a ++ Sheet lit m t).length=a+mass t
    have l : (Strip lit m a).length=a := length_law lit m a
    rw [List.length_append,l,ih]

theorem slip_law : SlipLaw := by
  intro r s v h
  have p : v.Perm (Sheet lit (timesAll r) s) := h.2
  exact p.length_eq.trans (raw_length _ _)

theorem weight_bound_law : WeightBoundLaw := by
  intro s a u
  change ∀ x∈s, 2≤x at u
  change 2*s.length+hits s a*(a-2)≤mass s
  induction s with
  | nil => simp [hits,mass]
  | cons b t ih =>
    have k := u b List.mem_cons_self
    have g := ih (fun x h => u x (List.mem_cons_of_mem b h))
    have f : hits (b::t) a=hits t a+(if b=a then 1 else 0) := by
      simp [hits,List.count_cons]
    rw [f,mass,List.length_cons]
    split
    · rw [Nat.succ_mul (hits t a) (a-2)];omega
    · rw [Nat.add_zero (hits t a)];omega

private theorem enough_mass {s : Row} (h : ∀ x∈s,2≤x) : 2*s.length≤mass s := by
  have e : 2*s.length+hits s 2*(2-2)≤mass s := weight_bound_law s 2 h
  simpa using e

private theorem small_rule {r : Row} (h : ∀ x∈r,2≤x) (e : Small r<3)
    {m : Nat} (q : timesAll r=m*2) : m=Small r := by
  have b := enough_mass h
  unfold Small minus total at e ⊢
  cases r with
  | nil => change 1=m*2 at q;omega
  | cons a t =>
    have u := h a List.mem_cons_self
    cases t with
    | nil =>
      simp only [mass,List.length_cons,List.length_nil,timesAll,Nat.mul_one] at e q ⊢
      omega
    | cons z w =>
      have v := h z (by simp)
      cases w with
      | nil =>
        simp only [mass,List.length_cons,List.length_nil,timesAll,Nat.mul_one] at e q ⊢
        have : a=2 := by omega
        subst a
        omega
      | cons y w =>
        simp only [List.length_cons] at e b
        omega

theorem small_even_law : SmallEvenLaw := by
  intro r t h p q e
  have k := small_rule (r:=r) (m:=timesAll t) h e q
  have l : Small t≤timesAll t-1 := (product_law t p).1
  have g : 0<timesAll t := (width_law t Wings
    ⟨p,by simp [allN,implies,has,leN,Wings,two,push,blank],
      Nat.le_refl 3,(by decide : oddN 3=true)⟩).1.1
  change Small t<Small r
  omega

private theorem major {r s v : Row} (o : Origin r s v) :
    3≤s.length ∧ 2*s.length≤mass s ∧ 0<hits s (high s) :=
  ⟨o.1.2.2.1,enough_mass o.1.2.1,List.count_pos_iff.mpr (first_aux s (ready o).2.1)⟩

private theorem edge_cost {r s v : Row} (o : Origin r s v) (k : Nat)
    (p : k≤hits s (high s)) :
    2*s.length+k*(high s-2)≤mass s := by
  have g : 2*s.length+hits s (high s)*(high s-2)≤mass s :=
    weight_bound_law s (high s) o.1.2.1
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ p) _) g

private theorem decomp (r s : Row) :
    Drawers r s=2*(Small r)+(2*mass s-s.length) := rfl

theorem shared_law : SharedLaw := by
  intro r s v t u w c d e y
  obtain ⟨a,b,_,_,eq⟩ := e
  have du : high u=d+(d+1)-1 := y.2.2.2
  have f : 8≤d := (fundamental_law _ _ y.1).2
  obtain ⟨l,z,g⟩ := major b
  have p := edge_cost b 1 g
  change 4*d+5≤Drawers r s
  unfold eqN at eq
  rw [eq,decomp]
  omega

private theorem repeat_peak {r s v t u w : Row} {c d : Nat}
    (e : MatchAll r s v t u w)
    (y : Bridge (timesAll r) (timesAll t) (high s) (high u) c d) :
    2≤hits s (high s) := by
  obtain ⟨⟨a,b,_⟩,_,_,_,eq⟩ := e
  have sc : high s=Span c 0 := y.2.2.1
  have du : high u=Span d 1 := y.2.2.2
  obtain ⟨⟨x,_⟩,q,_⟩ := peak_law _ _ _ c 0 (ready a) y.1.1 (by decide : 0≤1) sc
  obtain ⟨⟨z,_⟩,k,_⟩ := peak_law _ _ _ d 1 (ready b) y.1.2.1 (by decide : 1≤1) du
  change hits v (Crown _ _ _) = 1*hits s (Span c 0) at q
  change hits w (Crown _ _ _) = 2*hits u (Span d 1) at k
  unfold eqN at eq x z
  have f := (major b).2.2
  rw [x,z,q,k,← sc,← du] at eq
  omega

theorem full_law : FullLaw := by
  intro r s v t u w c d e y
  obtain ⟨a,b,_,_,eq⟩ := e.1
  have f : 6≤c := (fundamental_law _ _ y.1).1
  have g : high s=c+(c+0)-1 := y.2.2.1
  have p := edge_cost a 2 (repeat_peak e y)
  have l : 3≤u.length := b.1.2.2.1
  have k : 3≤s.length := a.1.2.2.1
  have o : s.length%2=1 := of_decide_eq_true a.1.2.2.2
  have x : v.length=mass s := slip_law _ _ _ a
  have z : w.length=mass u := slip_law _ _ _ b
  have q : v.length=w.length := e.2.1
  unfold eqN at eq
  rw [decomp,decomp t] at eq
  change 8*c+3≤Drawers r s
  rw [decomp]
  by_cases le : Small r<3
  · have hz : Small t<Small r := small_even_law r t a.1.1 b.1.1 y.2.1 le
    omega
  · omega

private theorem on_match {r s v t u w : Row} (p : MatchSize r s v t u w) :
    ∃ c d, Bridge (timesAll r) (timesAll t) (high s) (high u) c d := by
  obtain ⟨a,b,g,z,_⟩ := p
  have e : Fits r s v (high v) (below v (high v)) := ⟨a,rfl,rfl⟩
  exact bridge_law _ _ _ _ _ _ (observer_law _ _ _ _ _ e)
    (observer_law _ _ _ _ _ ⟨b,z⟩) g

theorem smallest_law : SmallestLaw := by
  rintro n ⟨r,s,v,t,u,w,p,k⟩
  obtain ⟨c,d,f⟩ := on_match p
  have a : 8≤d := (fundamental_law _ _ f.1).2
  have l : 4*d+5≤Drawers r s := shared_law _ _ _ _ _ _ c d p f
  change 37≤n
  unfold eqN at k
  omega

theorem full_minimum_law : FullMinimumLaw := by
  rintro n ⟨r,s,v,t,u,w,p,k⟩
  obtain ⟨c,d,f⟩ := on_match p.1
  have a : 6≤c := (fundamental_law _ _ f.1).1
  have l : 8*c+3≤Drawers r s := full_law _ _ _ _ _ _ c d p f
  change 51≤n
  unfold eqN at k
  omega

theorem small_hit_law : SmallHitLaw := by
  have a : Valid [2] SouthRow := by
    simp [Valid,SouthRow,push,blank,allN,has,both,leN,two,three,eleven,implies,eqB,oddN,total,lit]
  have b : Valid [] EastRow := by
    simp [Valid,EastRow,Spare,push,blank,allN,has,both,leN,two,three,sixteen,implies,eqB,oddN,total,lit]
  exact ⟨[2],SouthRow,Mail [2] SouthRow,[],EastRow,Mail [] EastRow,
    ⟨made a,made b,(by decide : 1<2),⟨rfl,rfl⟩,rfl⟩,rfl⟩

private theorem side_bounds {c d : Nat} (w : Overlap c d) : c≤d ∧ 2*d<3*c := by
  have a : 6≤c := (fundamental_law _ _ w).1
  have b : 8≤d := (fundamental_law _ _ w).2
  have t : 2*(c*c)=d*(d+1) := w.2.2
  have p : 0<c*c := Nat.mul_pos (by omega) (by omega)
  have g : c≤d := by
    by_cases e : c≤d
    · exact e
    · have k := Nat.mul_le_mul (show d≤c by omega) (show d+1≤c by omega)
      omega
  refine ⟨g,?_⟩
  by_cases h : 2*d<3*c
  · exact h
  · have k := Nat.mul_le_mul (show 3*c≤2*d by omega) (show 3*c≤2*d by omega)
    rw [Nat.mul_succ] at t
    have f (i j : Nat) : (i*j)*(i*j)=i*i*(j*j) := by
      rw [Nat.mul_assoc,Nat.mul_left_comm j i,← Nat.mul_assoc]
    rw [f,f] at k
    omega

private theorem river_ok {c d : Nat} (w : Overlap c d) :
    Valid Wings (River c) ∧ Valid Stone (Hill c d) ∧
    2≤FillFactor c d ∧ FillFactor c d<Span d 1 ∧ 2<Span c 0 := by
  have x : 6≤c := (fundamental_law _ _ w).1
  obtain ⟨a,b⟩ := side_bounds w
  have k : 2≤FillFactor c d := by unfold FillFactor times two minus;omega
  have z : FillFactor c d<Span d 1 := by unfold FillFactor Span one addN times two minus;omega
  have y : 2<Span c 0 := by unfold Span one addN minus;omega
  have l : 2≤Span d one := Nat.le_trans k (Nat.le_of_lt z)
  have g : 2≤Span c zero := Nat.le_of_lt y
  refine ⟨?_,?_,k,z,y⟩
  · simp [Valid,both,allN,implies,has,leN,River,Wings,push,blank,two,three,total,eqB,oddN,lit,g]
  · simp [Valid,both,allN,implies,has,leN,Hill,Stone,push,blank,two,three,four,total,eqB,oddN,lit,l,k]

private theorem linear_sum (c d : Nat) (w : Overlap c d) :
    mass (River c)=4*c ∧ mass (Hill c d)=4*c ∧
    Drawers Wings (River c)=Edge c ∧ Drawers Stone (Hill c d)=Edge c := by
  have x : 6≤c := (fundamental_law _ _ w).1
  obtain ⟨a,b⟩ := side_bounds w
  simp only [mass,Drawers,Stone,Wings,River,Hill,push,Span,blank,FillFactor,
    times,addN,eight,three,two,four,total,Edge,minus,one,zero,List.length_cons,List.length_nil]
  omega

private theorem major_peaks (c d : Nat) (w : Overlap c d) :
    high (River c)=Span c 0 ∧ high (Hill c d)=Span d 1 ∧
    hits (River c) (Span c 0)=2 ∧ hits (Hill c d) (Span d 1)=1 := by
  obtain ⟨_,_,k,z,y⟩ := river_ok w
  have a : FillFactor c d ≠ Span d 1 := Nat.ne_of_lt z
  have b : 2 ≠ Span c 0 := Nat.ne_of_lt y
  constructor
  · change max 2 (max (Span c 0) (max (Span c 0) 0))=_
    omega
  constructor
  · change max (FillFactor c d) (max (FillFactor c d) (max (Span d 1) 0))=_
    omega
  simp [River,Hill,push,two,zero,one,blank,hits,a,b]

theorem construct_law : ConstructLaw := by
  intro c d w
  obtain ⟨ra,hb,_⟩ := river_ok w
  have r := made ra
  have t := made hb
  obtain ⟨x,y,p,q⟩ := major_peaks c d w
  obtain ⟨a,b,l,n⟩ := linear_sum c d w
  obtain ⟨⟨h,j⟩,k,_⟩ := peak_law _ _ _ c 0 (ready r) w.1 (by decide : 0≤1) x
  obtain ⟨⟨f,g⟩,z,_⟩ := peak_law _ _ _ d 1 (ready t) w.2.1 (by decide : 1≤1) y
  have cmp : Crown (timesAll Wings) c 0=Crown (timesAll Stone) d 1 := by
    have e : 2*(c*c)=d*(d+1) := w.2.2
    change 8*(c*c)=4*(d*(d+1))
    rw [←e]
    omega
  have sh : Shelf (timesAll Wings) c 0=Shelf (timesAll Stone) d 1 := by
    unfold Shelf
    rw [cmp]
    rfl
  unfold eqN at h j k f g z
  have up := f.trans (cmp.symm.trans h.symm)
  have down := g.trans (sh.symm.trans j.symm)
  refine ⟨⟨⟨r,t,(by decide : 4<8),⟨up,down⟩,l.trans n.symm⟩,
    ?_,up.symm,down.symm,?_⟩,l⟩
  · exact (raw_length _ _).trans (a.trans (b.symm.trans (raw_length _ _).symm))
  · rw [h,f,k,z,p,q]
    rfl

theorem sharp_law : SharpLaw := by
  intro c d w
  exact ⟨_,_,_,_,_,_,construct_law c d w⟩

private theorem seed : Overlap 6 8 :=
  ⟨(by decide : 2≤6),(by decide : 2≤8),rfl⟩

theorem fifty_one_law : FiftyOneLaw := by
  exact sharp_law _ _ seed

theorem renew_law : RenewLaw := by
  intro c d w
  have c0 : 6≤c := (fundamental_law _ _ w).1
  have d0 : 8≤d := (fundamental_law _ _ w).2
  have t : 2*(c*c)=d*(d+1) := w.2.2
  rw [Nat.mul_succ] at t
  unfold both Overlap leN eqN ltN two successor times
  have p : FirstNext c d = c+c+c+(d+d)+1 := by
    unfold FirstNext successor addN times three two;omega
  have q : OtherNext c d = c+c+c+c+(d+d+d)+1 := by
    unfold OtherNext successor addN times four three;omega
  rw [p,q]
  refine ⟨⟨by omega,by omega,?_⟩,by omega,by omega⟩
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_comm d c]
  omega

theorem larger_law : LargerLaw := by
  intro n
  have g : ∃ c d, Overlap c d ∧ n<c := by
    induction n with
    | zero => exact ⟨6,8,seed,by decide⟩
    | succ n ih =>
      obtain ⟨c,d,t,e⟩ := ih
      obtain ⟨o,a,_⟩ := renew_law _ _ t
      change c<FirstNext c d at a
      exact ⟨_,_,o,by omega⟩
  obtain ⟨c,d,o,k⟩ := g
  exact ⟨c,d,o,(show n<8*c+3 by omega),sharp_law _ _ o⟩

private theorem fill_bound (n : Nat) : high (fill n)≤2 ∧ ∀ a∈fill n,2≤a := by
  induction n with
  | zero => exact ⟨(by decide : 0≤2),fun _ h => False.elim (List.not_mem_nil h)⟩
  | succ n ih =>
    unfold fill at *
    rw [List.replicate_succ]
    exact ⟨Nat.max_le.mpr ⟨Nat.le_refl _,ih.1⟩,fun a h =>
      (List.mem_cons.mp h).elim (fun e => Nat.le_of_eq e.symm) (ih.2 a)⟩

theorem no_cap_law : NoCapLaw := by
  intro h j m w n
  obtain ⟨a,x⟩ := (scale_menu_law h j m).mp w
  obtain ⟨p,e⟩ := partner_ok (m:=m) x.1
  have f := factor_ok x
  let l := 2*n+2
  have q : high (a::fill l)=a := Nat.max_eq_left (Nat.le_trans (fill_bound l).1 f)
  have y : (a::fill l).length=2*n+3 := by simp [fill,l]
  have z : Valid (Partner m) (a::fill l) := by
    refine ⟨e,?_,(show 3≤(a::fill l).length by omega),?_⟩
    · intro b t
      exact (List.mem_cons.mp t).elim (fun g => g.symm ▸ f) ((fill_bound l).2 b)
    · change decide ((a::fill l).length%2=1)=true
      exact decide_eq_true (by omega)
  have o := made z
  refine ⟨_,_,_,⟨o,reverse_law _ _ _ _ _ o ?_⟩,p,?_⟩
  · rw [q,p];exact x
  · have g := (major o).2.1
    unfold ltN
    rw [decomp]
    omega

theorem small_reach_law : SmallReachLaw := by
  intro c d w
  have a : 6≤c := (fundamental_law _ _ w).1
  have b : 8≤d := (fundamental_law _ _ w).2
  obtain ⟨g,z⟩ := side_bounds w
  have p : 2≤WestFill c d := by unfold WestFill minus addN two;omega
  have q : WestFill c d≤Span c 0 := by unfold WestFill Span minus addN two one;omega
  have lc : 2≤Span c zero := Nat.le_trans p q
  have ld : 2≤Span d one := by unfold Span minus one addN;omega
  have l : high (Lime c d)=Span c 0 := by
    change max (Span c 0) (max (WestFill c d) (max (WestFill c d) 0))=_
    omega
  have t : high (Plum d)=Span d 1 := Nat.max_eq_left ld
  have u : Valid OnePart (Lime c d) := by
    simp [Valid,OnePart,both,Lime,push,blank,leN,two,allN,has,implies,oddN,total,three,eqB,lit,p,lc]
  have v : Valid blank (Plum d) := by
    simp [Valid,both,Plum,Spare,push,blank,leN,two,allN,has,implies,oddN,total,three,eqB,lit,ld]
  have r := made u
  have s := made v
  obtain ⟨⟨h,j⟩,_⟩ := peak_law _ _ _ c 0 (ready r) w.1 (by decide : 0≤1) l
  obtain ⟨⟨f,y⟩,_⟩ := peak_law _ _ _ d 1 (ready s) w.2.1 (by decide : 1≤1) t
  have cmp : Crown (timesAll OnePart) c 0=Crown (timesAll blank) d 1 := by
    have e : 2*(c*c)=d*(d+1) := w.2.2
    change 2*(c*c)=1*(d*(d+1))
    rw [Nat.one_mul,e]
  have sh : Shelf (timesAll OnePart) c 0=Shelf (timesAll blank) d 1 := by
    unfold Shelf
    rw [cmp]
    rfl
  have sizes : Drawers OnePart (Lime c d)=LowEdge d ∧ Drawers blank (Plum d)=LowEdge d := by
    simp only [Drawers,OnePart,Lime,Plum,Spare,WestFill,push,blank,Span,
      LowEdge,minus,times,addN,zero,one,two,four,five,total,mass,List.length_cons,List.length_nil]
    omega
  have up := Eq.trans f (cmp.symm.trans (Eq.symm h))
  have down := Eq.trans y (sh.symm.trans (Eq.symm j))
  exact ⟨⟨r,s,(by decide : 1<2),⟨up,down⟩,sizes.1.trans sizes.2.symm⟩,
    ⟨w,rfl,l,t⟩,sizes.1⟩

theorem large_reach_law : LargeReachLaw := by
  intro c d w
  obtain ⟨x,y,_⟩ := major_peaks c d w
  exact ⟨w,rfl,x,y⟩

private theorem strict_peak {m x y : Nat} (p : Nat) (hm : 0<m) (e : x<y) :
    Crown m x p<Crown m y p := by
  apply Nat.mul_lt_mul_of_pos_left _ hm
  have a := Nat.mul_le_mul_left x (Nat.add_le_add_right (Nat.le_of_lt e) p)
  have b := Nat.mul_lt_mul_of_pos_right e (show 0<y+p by omega)
  exact Nat.lt_of_le_of_lt a b

theorem locate_law : LocateLaw := by
  intro h m c p x hm b l
  have g : Crown m c p≤h := b.1
  have k : h<Crown m (c+1) p := b.2
  change h=Crown m x p at l
  change x=c
  by_cases lt : x<c
  · have a := strict_peak (m:=m) p hm lt
    omega
  by_cases e : x=c
  · exact e
  · have a : Crown m (c+1) p≤Crown m x p := Nat.mul_le_mul_left m
      (Nat.mul_le_mul (by omega) (show c+1+p≤x+p by omega))
    omega

private theorem square_iff (h j c : Nat) : SquareOK h j c=true ↔
    j<h ∧ 2≤c ∧ h=Crown (h-j) c 0 := by
  unfold SquareOK andB atLeast successor sameN two Delta zero minus
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact Iff.rfl

private theorem triangle_iff (h j d : Nat) : TriangleOK h j d=true ↔
    j<h ∧ h=j+(h-j)/2*2 ∧ (j=0 ∨ 2≤d ∧ h=Crown ((h-j)/2) d 1) := by
  unfold TriangleOK andB orB atLeast successor sameN two Delta zero one minus times addN ratio
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  exact Iff.rfl

theorem report_law : ReportLaw := by
  intro h j c d m b
  have k := scale_menu_law h j m
  constructor
  · intro f
    obtain ⟨a,p,z⟩ := k.mp f
    change 0<m at p
    rcases z with ⟨_,e,q⟩|⟨x,_,r,e,q⟩|⟨y,_,r,e,q⟩
    · change h=m*2 at e
      change j=0 at q
      right
      exact ⟨(triangle_iff _ _ _).mpr ⟨by omega,by omega,Or.inl q⟩,(show m=(h-j)/2 by omega)⟩
    · change h=j+m*1 at q
      have t : j<h := by omega
      have eq : m=h-j := by omega
      subst m
      have g : x=c := locate_law _ _ c 0 x p (b t).1 e
      subst x
      exact Or.inl ⟨(square_iff _ _ _).mpr ⟨t,r,e⟩,rfl⟩
    · change h=j+m*2 at q
      have t : j<h := by omega
      have eq : m=(h-j)/2 := by omega
      subst m
      have g : y=d := locate_law _ _ d 1 y p ((b t).2 q) e
      subst y
      exact Or.inr ⟨(triangle_iff _ _ _).mpr ⟨t,q,Or.inr ⟨r,e⟩⟩,rfl⟩
  · intro ok
    apply k.mpr
    rcases ok with ⟨e,q⟩|⟨e,q⟩
    · obtain ⟨t,l,r⟩ := (square_iff _ _ _).mp e
      change m=h-j at q
      subst m
      refine ⟨Span c 0,(show 0<h-j by omega),Or.inr (Or.inl ⟨c,rfl,l,r,?_⟩)⟩
      change h=j+(h-j)*1
      omega
    · obtain ⟨t,l,r⟩ := (triangle_iff _ _ _).mp e
      change m=(h-j)/2 at q
      subst m
      have pos : 0<(h-j)/2 := by omega
      rcases r with q|⟨a,k1⟩
      · exact ⟨2,pos,Or.inl ⟨rfl,(show h=(h-j)/2*2 by omega),q⟩⟩
      · exact ⟨Span d 1,pos,Or.inr (Or.inr ⟨d,rfl,a,k1,l⟩)⟩

theorem ask_law : AskLaw := by
  intro h j c d b
  constructor
  · rintro ⟨m,n,p,f,g⟩
    have a := (report_law h j c d m b).mp f
    have k := (report_law h j c d n b).mp g
    unfold Allows either both eqN Delta minus ratio two at a k
    unfold ltN at p
    rcases a with ⟨l,z⟩|⟨l,z⟩ <;> rcases k with ⟨r,t⟩|⟨r,t⟩
    · omega
    · exact ⟨l,r⟩
    · omega
    · omega
  · rintro ⟨l,r⟩
    have p := ((square_iff _ _ _).mp l).1
    exact ⟨h-j,(h-j)/2,(show (h-j)/2<h-j by omega),
      (report_law h j c d _ b).mpr (Or.inl ⟨l,rfl⟩),
      (report_law h j c d _ b).mpr (Or.inr ⟨r,rfl⟩)⟩

theorem direction_law : DirectionLaw := by
  intro h j r s v w o
  obtain ⟨c,d,n,t,k,x,y⟩ := (tie_law h j).mp w
  have b : 6≤c := (fundamental_law _ _ t).1
  have g : 0<n := k
  change h=n*2*(c*c) at x
  change h=j+n*2 at y
  have z := Nat.mul_le_mul_left (n*2) (Nat.mul_le_mul b b)
  have t0 : ¬h≤3*(h-j) := by omega
  have e : timesAll r=ReadScale v := (necessity_law _ _ _ o.1).1
  have q : high v=h := o.2.1
  have a : below v (high v)=j := o.2.2
  unfold ReadScale Formula at e
  rw [a,q] at e
  unfold choose orB atLeast times three ratio two minus at e
  unfold both iffP eqB eqN off lit Delta minus ratio two
  cases hh : Twin v <;> simp [hh,t0] at e ⊢ <;> omega

end OneMoreBit
