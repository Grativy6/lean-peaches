import TwoMore

/-! The ledger number. Every schedule has a trailing zero for its last vertex. -/
namespace LedgerNumber
open RunNames LineItems

abbrev Row := List Nat
abbrev Book := List Row
def allRows (p : Row → Prop) := ∀ r, p r
def mem (e : Row) (v : Book) := e ∈ v
def distinct (v : Book) := v.Nodup
def size (v : Book) := v.length
def width (r : Row) := r.length
def front (r : Row) := r.headD 0
def atBin (r : Row) (i : Nat) := r[i]?.getD 0
def mass (r : Row) := r.sum
def fill (n : Nat) := List.replicate n 1
def lessHead (x : Nat) : Row → Row
  | [] => []
  | a::r => (a-x)::r
def up : Row → Row
  | [] => []
  | e::t => (e+1)::t

def valid : Row → Row → Prop
  | [],[] => True
  | a::r,x::t => x≤a ∧ x≤front r ∧ valid (lessHead x r) t
  | _,_ => False

def block : Row → Prop
  | [] => True
  | a::r => block r ∧ (a=0 ∨ (a=1 ∧ (mass r=0 ∨ front r=1)))

def enabled (a : Nat) (r : Row) (q : Nat) :=
  decide (0<a ∧ 0<front r ∧ q≠1)

def leaf (q : Nat) : Book := if q≤1 then [[]] else []

def book : Nat → Row → Nat → Book
  | 0,_,q => leaf q
  | _+1,[],q => leaf q
  | h+1,a::r,q =>
    (book h r q).map (List.cons 0) ++
     (if enabled a r q then (book h ((a-1)::lessHead 1 r) (q-1)).map up else [])

def binom : Nat → Nat → Nat
  | 0,0 => 1
  | 0,_+1 => 0
  | _+1,0 => 1
  | m+1,j+1 => binom m (j+1) + binom m j

def fib : Nat → Nat
  | 0 => 1
  | 1 => 1
  | m+2 => fib (m+1) + fib m

def bound (m : Nat) : Nat → Nat
  | 0 => fib m
  | j+1 => binom (m-j) j

def chart (r : Row) (i : Nat) := atBin r i
def shifts (e : Row) : View
  | 0 => 0
  | i+1 => atBin e i
def stock (n : Nat) (a b : View) := (List.range n).map (TwoMore.Room n a b)
def eqRow (e d : Row) := e=d
def extract (n : Nat) (z : View) := (List.range n).map (fun i => z (i+1))
def page (v : Book) (i : Nat) := v[i]?.getD []
def someRows (p : Row → Prop) := ∃ r, p r
def carry (c : Nat) (e : Row) : View
  | 0 => c
  | i+1 => atBin e i

def Space : Row → Nat :=
fun r => addN (mass r) (width r)

def Catalog : Row → Nat → Book :=
fun r q => book (Space r) r q

def Count : Row → Nat → Nat :=
fun r q => size (Catalog r q)

def Admits : Row → Nat → Row → Prop :=
fun r q e => both (valid r e) (either (eqN q zero) (eqN q (successor (mass e))))

def Taggable : Row → Nat → Nat → Prop :=
fun r q w => CanLabel (Count r q) (power w)

def Whole : Row → Nat :=
fun r => Count r zero

def Slice : Row → Nat → Nat :=
fun r j => Count r (successor j)

def Named : Nat → View → View → Row → View :=
fun n a b e => TwoMore.Lift n a b (shifts e)

def Matches : Nat → View → View → Prop :=
fun n f g => allN (fun i => implies (leN i n) (eqN (f i) (g i)))

def SameTotal : Nat → View → View → Nat → View → Prop :=
fun n a b q f => either (eqN q zero) (someN (fun j => both (eqN q (successor j))
  (eqN (TwoMore.Amount n f) (addN (TwoMore.Low n a b) j))))

def ListingLaw : Prop :=
allRows (fun r => allN (fun q => allRows (fun e =>
  iffP (mem e (Catalog r q)) (Admits r q e))))

def DistinctLaw : Prop :=
allRows (fun r => allN (fun q =>
  distinct (Catalog r q)))

def CeilingLaw : Prop :=
allRows (fun r => allN (fun q =>
  leN (Count r q) (bound (mass r) q)))

def AchieveLaw : Prop :=
allRows (fun r => allN (fun q =>
  implies (block r) (eqN (Count r q) (bound (mass r) q))))

def EqualityLaw : Prop :=
allRows (fun r =>
  iffP (eqN (Whole r) (fib (mass r))) (block r))

def FibonacciLaw : Prop :=
allRows (fun r =>
  leN (Whole r) (fib (mass r)))

def BinomialLaw : Prop :=
allRows (fun r => allN (fun j =>
  leN (Slice r j) (binom (TwoMore.subN (mass r) j) j)))

def SingletonLaw : Prop :=
allN (fun m => allN (fun q =>
  both (eqN (mass (fill m)) m) (eqN (Count (fill m) q) (bound m q))))

def TagsLaw : Prop :=
allRows (fun r => allN (fun q => allN (fun w =>
  iffP (Taggable r q w) (leN (Count r q) (power w)))))

def WorstLaw : Prop :=
allN (fun m => allN (fun q => allN (fun w =>
  iffP (allRows (fun r => implies (eqN (mass r) m) (Taggable r q w)))
    (leN (bound m q) (power w)))))

def PageLaw : Prop :=
allRows (fun r => allN (fun q => allN (fun i =>
  implies (ltN i (Count r q)) (Admits r q (page (Catalog r q) i)))))

def NumberLaw : Prop :=
allRows (fun r => allN (fun q => allRows (fun e =>
  implies (Admits r q e) (someN (fun i => both (ltN i (Count r q))
    (eqRow (page (Catalog r q) i) e))))))

def SeparateLaw : Prop :=
allRows (fun r => allN (fun q => allN (fun i => allN (fun j =>
  implies (ltN i (Count r q)) (implies (ltN j (Count r q))
    (implies (eqRow (page (Catalog r q) i) (page (Catalog r q) j)) (eqN i j)))))))

def TradeLaw : Prop :=
allRows (fun r => allRows (fun e =>
  iffP (valid r e) (both (eqN (width e) (width r))
    (TwoMore.Trade (width r) (chart r) (shifts e)))))

def WitnessLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b => allN (fun q => allRows (fun e =>
  implies (TwoMore.Fits n a b) (implies (mem e (Catalog (stock n a b) q))
    (both (TwoMore.Flows n a b (Named n a b e)) (SameTotal n a b q (Named n a b e)))))))))

def AllLedgersLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b => allN (fun q => allMap (fun f =>
  implies (TwoMore.Flows n a b f) (implies (SameTotal n a b q f)
    (someRows (fun e => both (mem e (Catalog (stock n a b) q))
      (Matches n f (Named n a b e))))))))))

def OneNameLaw : Prop :=
allN (fun n => allMap (fun a => allMap (fun b => allN (fun q => allRows (fun e => allRows (fun d =>
  implies (mem e (Catalog (stock n a b) q)) (implies (mem d (Catalog (stock n a b) q))
    (implies (Matches n (Named n a b e) (Named n a b d)) (eqRow e d)))))))))

def RealizeLaw : Prop :=
allRows (fun r =>
  both (TwoMore.Fits (width r) (chart r) (shifts r))
    (eqRow (stock (width r) (chart r) (shifts r)) r))



private theorem sum_head (a : Nat) (r : Row) : mass (a::r)=a+mass r :=
  List.sum_cons

private theorem debt (a : Nat) (r : Row) : Space r < Space (a::r) := by
  unfold Space width addN
  rw [sum_head,List.length_cons]
  omega

private theorem enabled_iff (a : Nat) (r : Row) (q : Nat) :
    enabled a r q=true ↔ 0<a ∧ 0<front r ∧ q≠1 := by simp [enabled]

private theorem costs {a q : Nat} {r : Row} (h : enabled a r q=true) :
    Space ((a-1)::lessHead 1 r)<Space (a::r) ∧
    mass (a::r)=mass ((a-1)::lessHead 1 r)+2 := by
  have p := (enabled_iff _ _ _).mp h
  cases r with
  | nil => simp [front] at p
  | cons b r =>
    change 0<a ∧ 0<b ∧ q≠1 at p
    unfold Space width addN
    simp only [lessHead,sum_head,List.length_cons]
    omega

private theorem zero_head (a : Nat) (r : Row) (q : Nat) (e : Row) :
    Admits (a::r) q (0::e) ↔ Admits r q e := by
  have w : lessHead 0 r=r := by cases r <;> simp [lessHead]
  simp [Admits,valid,w,both,either,eqN,zero,successor,sum_head]

private theorem step_head (a : Nat) (r : Row) (q x : Nat) (t : Row) :
    Admits (a::r) q ((x+1)::t) ↔
      enabled a r q=true ∧ Admits ((a-1)::lessHead 1 r) (q-1) (x::t) := by
  rw [enabled_iff]
  have l : front (lessHead 1 r)=front r-1 := by cases r <;> rfl
  have z : lessHead x (lessHead 1 r)=lessHead (x+1) r := by
    cases r <;> simp [lessHead,Nat.sub_sub,Nat.add_comm]
  unfold Admits both either eqN zero successor
  rw [valid,valid,l,z,sum_head,sum_head]
  constructor
  · rintro ⟨⟨h,k,e⟩,c⟩
    exact ⟨⟨by omega,by omega,by omega⟩,⟨by omega,by omega,e⟩,by omega⟩
  · rintro ⟨⟨h,k,n⟩,⟨u,v,e⟩,c⟩
    exact ⟨⟨by omega,by omega,e⟩,by omega⟩

private theorem clean_map (f : Row → Row) (inj : ∀ x y,f x=f y → x=y)
    {v : Book} (p : v.Nodup) : (v.map f).Nodup := by
  induction v with
  | nil => exact List.nodup_nil
  | cons a w ih =>
    rw [List.nodup_cons] at p
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih p.2⟩
    intro h
    obtain ⟨b,hb,e⟩ := List.mem_map.mp h
    exact p.1 ((inj b a e) ▸ hb)

private theorem ups {e d : Row} (h : up e=up d) : e=d := by
  cases e <;> cases d <;> simp_all [up]

private theorem leaf_ok (q : Nat) :
    (leaf q).Nodup ∧ ∀ e,e∈leaf q ↔ Admits [] q e := by
  constructor
  · unfold leaf;split <;> simp
  · intro e
    cases e <;> unfold leaf <;> split <;>
      simp [Admits,valid,both,either,eqN,zero,successor,mass] <;> omega

private theorem enum_ok (h : Nat) (r : Row) (q : Nat) (p : Space r≤h) :
    (book h r q).Nodup ∧ ∀ e,e∈book h r q ↔ Admits r q e := by
  induction h generalizing r q with
  | zero =>
    cases r with
    | nil => exact leaf_ok q
    | cons a r => have t := debt a r;omega
  | succ h ih =>
    cases r with
    | nil => exact leaf_ok q
    | cons a r =>
      have smaller := debt a r
      obtain ⟨w,left⟩ := ih r q (by omega)
      let nxt := (a-1)::lessHead 1 r
      let rest := if enabled a r q then (book h nxt (q-1)).map up else []
      have other (e : Row) : e ∈ rest ↔
          enabled a r q=true ∧ ∃ u,Admits nxt (q-1) u ∧ up u=e := by
        unfold rest
        split
        · rename_i test
          have k : Space nxt≤h := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (costs test).1 p)
          rw [List.mem_map]
          simp only [test,true_and,(ih nxt (q-1) k).2]
        · rename_i test
          simp [test]
      rw [book]
      constructor
      · apply List.nodup_append.mpr
        refine ⟨clean_map _ (by intro x y l;exact (List.cons.inj l).2) w,?_,?_⟩
        · split
          · rename_i t
            have k := (costs t).1
            exact clean_map up (fun _ _ => ups) (ih nxt (q-1) (by unfold nxt;omega)).1
          · exact List.nodup_nil
        · intro x l y j e
          obtain ⟨_,_,rfl⟩ := List.mem_map.mp l
          obtain ⟨_,u,_,rfl⟩ := (other y).mp j
          cases u <;> simp [up] at e
      · intro e
        rw [List.mem_append,other e,List.mem_map]
        constructor
        · rintro (⟨u,v,rfl⟩ | ⟨t,u,v,rfl⟩)
          · exact (zero_head _ _ _ _).mpr ((left u).mp v)
          · cases u with
            | nil => exact False.elim v.1
            | cons x tail => exact (step_head _ _ _ _ _).mpr ⟨t,v⟩
        · intro v
          cases e with
          | nil => exact False.elim v.1
          | cons x tail =>
            cases x with
            | zero => exact .inl ⟨tail,(left _).mpr ((zero_head _ _ _ _).mp v),rfl⟩
            | succ x =>
              obtain ⟨t,l⟩ := (step_head _ _ _ _ _).mp v
              exact .inr ⟨t,x::tail,l,rfl⟩

theorem listing_law : ListingLaw := by
  intro r q e
  exact (enum_ok (Space r) r q (Nat.le_refl _)).2 e

theorem distinct_law : DistinctLaw := by
  intro r q
  exact (enum_ok (Space r) r q (Nat.le_refl _)).1

private theorem zero_binom (i : Nat) : binom i 0=1 := by cases i <;> rfl

private theorem initial (q : Nat) : bound 1 q=bound 0 q := by
  cases q with
  | zero => rfl
  | succ j =>
    cases j with
    | zero => rfl
    | succ j =>
      change binom (1-(j+1)) (j+1)=binom (0-(j+1)) (j+1)
      rw [show 1-(j+1)=0 by omega,Nat.zero_sub]

private theorem next_bound (m q : Nat) :
    bound (m+2) q=bound (m+1) q+(if q=1 then 0 else bound m (q-1)) := by
  cases q with
  | zero => exact show fib (m+2)=fib (m+1)+fib m by rw [fib]
  | succ j =>
    cases j with
    | zero =>
      simp [bound,zero_binom]
    | succ j =>
      change binom (m+2-(j+1)) (j+1)=
        binom (m+1-(j+1)) (j+1)+(if j+2=1 then 0 else binom (m-j) j)
      rw [ite_eq_right (by omega),show m+1-(j+1)=m-j by omega]
      by_cases h : j≤m
      · rw [show m+2-(j+1)=m-j+1 by omega,binom]
      · rw [show m+2-(j+1)=0 by omega,show m-j=0 by omega]
        cases j with
        | zero => omega
        | succ _ => rfl

private theorem mono (q x y : Nat) (h : x≤y) : bound x q≤bound y q := by
  induction h with
  | refl => exact Nat.le_refl _
  | step l ih =>
    apply Nat.le_trans ih
    rename_i m
    cases m with
    | zero => rw [initial];exact Nat.le_refl _
    | succ m => rw [next_bound];omega

private theorem fib_pos (m : Nat) : 0<fib m :=
  show 1≤bound m 0 from mono 0 0 m (Nat.zero_le m)

private theorem fib_strict (x y : Nat) (h : x<y) (p : 1<y) : fib x<fib y := by
  obtain _|_|m := y
  · omega
  · omega
  have l : fib x≤fib (m+1) := mono 0 x (m+1) (by omega)
  have w := fib_pos m
  change fib x<fib (m+2)
  have step : fib (m+2)=fib (m+1)+fib m := by rw [fib]
  omega

private theorem leaf_size (q : Nat) : size (leaf q)=bound 0 q := by
  cases q with
  | zero => rfl
  | succ j =>
    cases j with
    | zero => rfl
    | succ j => simp [leaf,size,bound,binom]

private theorem branches (a h q : Nat) (r : Row) :
    size (book (h+1) (a::r) q)=size (book h r q) +
      (if enabled a r q then size (book h ((a-1)::lessHead 1 r) (q-1)) else 0) := by
  rw [book]
  unfold size
  split <;> simp

private theorem upper (h : Nat) (r : Row) (q : Nat) (p : Space r≤h) :
    size (book h r q) ≤ bound (mass r) q := by
  induction h generalizing r q with
  | zero =>
    cases r with
    | nil => exact Nat.le_of_eq (leaf_size q)
    | cons a r => have t := debt a r;omega
  | succ h ih =>
    cases r with
    | nil => exact Nat.le_of_eq (leaf_size q)
    | cons a r =>
      have small := debt a r
      have l := ih r q (by omega)
      rw [branches]
      split
      · rename_i test
        obtain ⟨w,d⟩ := costs test
        have ok := (enabled_iff _ _ _).mp test
        have s := sum_head a r
        have m := ih ((a-1)::lessHead 1 r) (q-1) (by omega)
        have t := mono q (mass r) (mass ((a-1)::lessHead 1 r)+1) (by omega)
        rw [d,next_bound,ite_eq_right ok.2.2]
        omega
      · rw [Nat.add_zero]
        exact Nat.le_trans l (mono _ _ _ (by rw [sum_head];omega))

theorem ceiling_law : CeilingLaw := by
  intro r q
  exact upper (Space r) r q (Nat.le_refl _)

private theorem full (h : Nat) (r : Row) (q : Nat) (p : Space r≤h) (b : block r) :
    size (book h r q) = bound (mass r) q := by
  induction h generalizing r q with
  | zero =>
    cases r with
    | nil => exact leaf_size q
    | cons a r => have t := debt a r;omega
  | succ h ih =>
    cases r with
    | nil => exact leaf_size q
    | cons a r =>
      rw [block] at b
      have small := debt a r
      rw [branches,ih r q (by omega) b.1,sum_head]
      rcases b.2 with e|⟨e,l⟩
      · subst a
        simp [enabled]
      · subst a
        rcases l with z|z
        · have low : front r≤mass r := by
            cases r with
            | nil => exact Nat.le_refl _
            | cons c t => rw [sum_head];exact Nat.le_add_right _ _
          have no : enabled 1 r q=false := by
            simp [enabled];omega
          rw [no,z]
          exact (initial q).symm
        · cases r with
          | nil => contradiction
          | cons c t =>
            change c=1 at z
            subst c
            have good : block (0::0::t) := by
              rw [block] at b
              exact ⟨⟨b.1.1,.inl rfl⟩,.inl rfl⟩
            have sz : Space (0::0::t)≤h := by
              unfold Space width addN at p ⊢
              simp only [sum_head,List.length_cons] at p ⊢
              omega
            have v := ih _ (q-1) sz good
            rw [sum_head,sum_head] at v
            rw [sum_head,show 1+(1+mass t)=mass t+2 by omega,next_bound,
                show 1+mass t=mass t+1 by omega]
            by_cases e : q=1
            · simp [enabled,e]
            · simp [enabled,e,front,lessHead]
              simpa only [Nat.zero_add] using v

theorem achieve_law : AchieveLaw := by
  intro r q h
  exact full (Space r) r q (Nat.le_refl _) h

private theorem tight (h : Nat) (r : Row) (p : Space r≤h)
    (win : size (book h r 0)=fib (mass r)) : block r := by
  induction h generalizing r with
  | zero =>
    cases r with
    | nil => exact True.intro
    | cons a r => have t := debt a r;omega
  | succ h ih =>
    cases r with
    | nil => exact True.intro
    | cons a r =>
      have small := debt a r
      have l : size (book h r 0) ≤ fib (mass r) := upper h r 0 (by omega)
      have s := sum_head a r
      rw [branches] at win
      rw [block]
      split at win
      · rename_i yes
        obtain ⟨w,d⟩ := costs yes
        obtain ⟨pos,k,_⟩ := (enabled_iff _ _ _).mp yes
        let u := (a-1)::lessHead 1 r
        have p2 : size (book h u (0-1))≤fib (mass u) := upper h u 0 (by unfold u;omega)
        change size (book h r 0)+size (book h u (0-1))=fib (mass (a::r)) at win
        have step : fib (mass (a::r))=fib (mass u+1)+fib (mass u) := by rw [d,fib]
        have m : fib (mass r) ≤ fib (mass u+1) :=
          mono 0 _ _ (by unfold u;omega)
        have ex : mass r=mass u+1 := by
          have low : front r≤mass r := by
            cases r with
            | nil => exact Nat.le_refl _
            | cons c t => rw [sum_head];exact Nat.le_add_right _ _
          have eq : fib (mass r)=fib (mass u+1) := by omega
          by_cases lt : mass r<mass u+1
          · have t := fib_strict _ _ lt (by omega);omega
          · unfold u at *;omega
        have tt := ih r (by omega) (by omega)
        refine ⟨tt,.inr ⟨by unfold u at *;omega,.inr ?_⟩⟩
        cases r with
        | nil => contradiction
        | cons b bs =>
          rw [block] at tt
          change 0<b at k
          change b=1
          omega
      · rw [Nat.add_zero] at win
        have z : fib (mass r) ≤ fib (mass (a::r)) := mono 0 _ _ (by omega)
        refine ⟨ih r (by omega) (by omega),?_⟩
        by_cases t : 1<mass (a::r)
        · left
          by_cases g : a=0
          · exact g
          · have v := fib_strict (mass r) _ (by omega) t;omega
        · omega

theorem equality_law : EqualityLaw := by
  intro r
  exact ⟨tight (Space r) r (Nat.le_refl _),achieve_law r 0⟩

theorem fibonacci_law : FibonacciLaw := by
  intro r
  exact ceiling_law r 0

theorem binomial_law : BinomialLaw := by
  intro r j
  exact ceiling_law r (j+1)

private theorem fill_good (m : Nat) : mass (fill m)=m ∧ block (fill m) := by
  induction m with
  | zero => exact ⟨rfl,True.intro⟩
  | succ m ih =>
    have w : fill (m+1)=1::fill m := by simp [fill,List.replicate_succ]
    rw [w,sum_head,ih.1,block]
    refine ⟨by omega,ih.2,.inr ⟨rfl,?_⟩⟩
    cases m with
    | zero => exact .inl rfl
    | succ m => right;simp [front,fill,List.replicate_succ]

theorem singleton_law : SingletonLaw := by
  intro m q
  obtain ⟨w,b⟩ := fill_good m
  have h : Count (fill m) q=bound (mass (fill m)) q := achieve_law _ _ b
  rw [w] at h
  exact ⟨w,h⟩

theorem tags_law : TagsLaw := by
  intro r q w
  exact RunNames.bits_law _ _

theorem worst_law : WorstLaw := by
  intro m q w
  constructor
  · intro h
    obtain ⟨p,c⟩ := singleton_law m q
    have t := (tags_law _ _ _).mp (h (fill m) p)
    unfold eqN at c
    unfold leN at t ⊢
    rw [← c];exact t
  · intro h r e
    unfold eqN at e
    apply (tags_law _ _ _).mpr
    apply Nat.le_trans (show Count r q≤bound (mass r) q from ceiling_law r q)
    rw [e];exact h

private theorem page_mem {v : Book} {i : Nat} (p : i<v.length) :
    page v i∈v := by
  unfold page
  rw [List.getElem?_eq_getElem p]
  exact List.getElem_mem p

private theorem page_inj {v : Book} (p : v.Nodup) (i j : Nat)
    (l : i<v.length) (u : j<v.length) (e : page v i=page v j) : i=j := by
  induction v generalizing i j with
  | nil => simp at l
  | cons a t ih =>
    rw [List.nodup_cons] at p
    simp only [List.length_cons] at l u
    cases i <;> cases j
    · rfl
    · rename_i j
      change a=page t j at e
      exact False.elim (p.1 (e.symm ▸ page_mem (v:=t) (i:=j) (by omega)))
    · rename_i i
      change page t i=a at e
      exact False.elim (p.1 (e ▸ page_mem (v:=t) (i:=i) (by omega)))
    · rename_i i j
      exact congrArg Nat.succ (ih p.2 i j (by omega) (by omega) e)

theorem page_law : PageLaw := by
  intro r q i p
  exact (listing_law _ _ _).mp (page_mem p)

theorem number_law : NumberLaw := by
  intro r q e h
  have m : e∈Catalog r q := (listing_law r q e).mpr h
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp m
  refine ⟨j.val,j.isLt,?_⟩
  unfold eqRow page
  rw [List.getElem?_eq_getElem j.isLt]
  rfl

theorem separate_law : SeparateLaw := by
  intro r q i j l u e
  exact page_inj (distinct_law r q) i j l u e

private theorem less_same (r : Row) : lessHead 0 r=r := by
  cases r <;> simp [lessHead]

private theorem chain (r e : Row) (c : Nat) :
    c≤front r ∧ valid (lessHead c r) e ↔
    e.length=r.length ∧ ∀ i,i≤r.length → carry c e i + atBin e i ≤ atBin r i := by
  induction r generalizing e c with
  | nil =>
    cases e with
    | nil =>
      simp only [front,List.headD_nil,lessHead,valid,List.length_nil]
      constructor
      · intro h
        refine ⟨True.intro,?_⟩
        intro i l
        have w : i=0 := by omega
        subst i
        exact h.1
      · rintro ⟨_,u⟩
        exact ⟨u 0 (Nat.le_refl _),True.intro⟩
    | cons x t => simp [lessHead,valid]
  | cons a r ih =>
    cases e with
    | nil => simp [lessHead,valid]
    | cons x t =>
      rw [lessHead,valid,ih t x]
      change c≤a ∧ x≤a-c ∧ t.length=r.length ∧
        (∀ i,i≤r.length → carry x t i+atBin t i≤atBin r i) ↔ _
      rw [List.length_cons,List.length_cons]
      have next (i : Nat) : carry c (x::t) (i+1)=carry x t i := by cases i <;> rfl
      constructor
      · rintro ⟨l,h,len,u⟩
        refine ⟨by omega,?_⟩
        intro i hi
        cases i with
        | zero => change c+x≤a;omega
        | succ j => rw [next];exact u j (by omega)
      · rintro ⟨len,u⟩
        have t0 : c+x≤a := u 0 (Nat.zero_le _)
        refine ⟨by omega,by omega,by omega,?_⟩
        intro i hi
        have w := u (i+1) (by omega)
        rw [next] at w
        exact w

theorem trade_law : TradeLaw := by
  intro r e
  have c := chain r e 0
  rw [less_same,and_iff_right (Nat.zero_le _)] at c
  have first (i : Nat) : shifts e i=carry 0 e i := by cases i <;> rfl
  constructor
  · intro h
    obtain ⟨l,t⟩ := c.mp h
    refine ⟨l,rfl,?_⟩
    intro i hi
    change shifts e i+atBin e i≤atBin r i
    rw [first];exact t i hi
  · rintro ⟨l,_,q⟩
    apply c.mpr
    refine ⟨l,?_⟩
    intro i hi
    rw [← first]
    exact q i hi

private theorem grid_len (n : Nat) (v : View) : width ((List.range n).map v)=n := by
  simp [width]

private theorem grid_at {n i : Nat} {v : View} (l : i<n) :
    atBin ((List.range n).map v) i=v i := by
  simp [atBin,List.getElem?_range l]

private theorem past {r : Row} {i : Nat} (h : width r≤i) : atBin r i=0 := by
  rw [atBin,List.getElem?_eq_none h];rfl

private theorem row_eq {e d : Row} (p : width e=width d)
    (h : ∀ i,i<width e → atBin e i=atBin d i) : e=d := by
  refine List.ext_getElem p ?_
  intro i l r
  have c := h i l
  unfold atBin at c
  rw [List.getElem?_eq_getElem l,List.getElem?_eq_getElem r] at c
  exact c

private theorem same_sum {n : Nat} {f g : View} (h : ∀ i,i≤n → f i=g i) :
    TwoMore.Amount n f=TwoMore.Amount n g := by
  induction n with
  | zero =>
    change 0+f 0=0+g 0
    rw [h 0 (by omega)]
  | succ n ih =>
    change TwoMore.Amount n f+f (n+1)=TwoMore.Amount n g+g (n+1)
    rw [ih (fun i l => h i (by omega)),h (n+1) (by omega)]

private theorem shift_sum (n : Nat) (e : Row) (w : width e=n) :
    TwoMore.Amount n (shifts e)=mass e := by
  have h : (List.range n).map (atBin e)=e := by
    refine row_eq ((grid_len _ _).trans w.symm) ?_
    intro i l
    rw [grid_len] at l
    exact grid_at l
  have main (i) : TwoMore.Amount i (shifts e)=mass ((List.range i).map (atBin e)) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change TwoMore.Amount i (shifts e)+atBin e i=_
      rw [ih,List.range_succ]
      simp [mass]
  exact (main n).trans (congrArg mass h)

private theorem amount_named {n a b e} (w : width e=n) :
    TwoMore.Amount n (Named n a b e)=TwoMore.Low n a b+mass e := by
  have add (i) : TwoMore.Amount i (Named n a b e)=
      TwoMore.Amount i (TwoMore.Base n a b)+TwoMore.Amount i (shifts e) := by
    induction i with
    | zero =>
      change 0+(TwoMore.Base n a b 0+0)=0+TwoMore.Base n a b 0+(0+0)
      omega
    | succ i ih =>
      change TwoMore.Amount i (Named n a b e)+(TwoMore.Base n a b (i+1)+shifts e (i+1))=
        TwoMore.Amount i (TwoMore.Base n a b)+TwoMore.Base n a b (i+1)+
        (TwoMore.Amount i (shifts e)+shifts e (i+1))
      omega
  rw [add,shift_sum _ _ w];rfl

private theorem empty_end {n a b} (p : TwoMore.Fits n a b) : TwoMore.Room n a b n=0 := by
  have l := ((TwoMore.baseline_law n a b).mp p).2.1 n (Nat.le_refl _)
  unfold TwoMore.Pad sameN choose zero eqN addN at l
  simp only [decide_true,ite_true] at l
  omega

private theorem source_at {n a b} (p : TwoMore.Fits n a b) (i : Nat) (l : i≤n) :
    chart (stock n a b) i = TwoMore.Room n a b i := by
  by_cases t : i=n
  · subst i
    rw [empty_end p]
    exact past (Nat.le_of_eq (grid_len _ _))
  · exact grid_at (by omega)

theorem witness_law : WitnessLaw := by
  intro n a b q e fit m
  obtain ⟨v,h⟩ := (listing_law _ _ _).mp m
  obtain ⟨w,p⟩ := (trade_law _ _).mp v
  have len : width (stock n a b)=n := grid_len _ _
  have short : width e=n := Eq.trans w len
  rw [len] at p
  constructor
  · apply (TwoMore.lift_law _ _ _ _).mpr
    refine ⟨fit,rfl,?_⟩
    intro i hi
    rw [← source_at fit i hi]
    exact p.2 i hi
  · rcases h with z|x
    · exact .inl z
    · exact .inr ⟨mass e,x,amount_named short⟩

private theorem convert (n a b f) (h : TwoMore.Flows n a b f) :
    ∃ e, valid (stock n a b) e ∧ Matches n f (Named n a b e) := by
  have fit := (TwoMore.reports_law _ _ _).mp ⟨f,h⟩
  obtain ⟨t,w⟩ := TwoMore.all_law _ _ _ _ h
  let z := TwoMore.Extra n a b f
  let e := extract n z
  have len : width (stock n a b)=n := grid_len _ _
  have we : width e=n := grid_len _ _
  have aligned (i : Nat) (hi : i≤n+1) : shifts e i=z i := by
    cases i with
    | zero => exact Eq.symm t.1
    | succ i =>
      change atBin e i=z (i+1)
      by_cases v : i<n
      · exact grid_at v
      · have y : i=n := by omega
        subst i
        have p : z n + z (n+1) ≤ TwoMore.Room n a b n := t.2 n (Nat.le_refl _)
        rw [empty_end fit] at p
        rw [past (Nat.le_of_eq we)]
        omega
  refine ⟨e,(trade_law _ _).mpr ⟨Eq.trans we len.symm,?_⟩,?_⟩
  · rw [len]
    refine ⟨rfl,?_⟩
    intro i hi
    change i≤n at hi
    change shifts e i+shifts e (i+1)≤chart (stock n a b) i
    rw [source_at fit i hi,aligned _ (by omega),aligned _ (by omega)]
    exact t.2 i hi
  · intro i hi
    change i≤n at hi
    change f i=TwoMore.Base n a b i+shifts e i
    rw [aligned _ (by omega)]
    exact w i hi

theorem all_ledgers_law : AllLedgersLaw := by
  intro n a b q f h t
  obtain ⟨e,v,w⟩ := convert _ _ _ _ h
  have len : width e=n := Eq.trans ((trade_law _ _).mp v).1 (grid_len _ _)
  refine ⟨e,(listing_law _ _ _).mpr ⟨v,?_⟩,w⟩
  have eq : TwoMore.Amount n f = TwoMore.Low n a b + mass e :=
    (same_sum (n:=n) (f:=f) (g:=Named n a b e) w).trans (amount_named len)
  rcases t with z|⟨j,u,r⟩
  · exact .inl z
  · right
    unfold eqN successor at u ⊢
    unfold eqN addN at r
    omega

theorem one_name_law : OneNameLaw := by
  intro n a b q e d h k p
  have l : width (stock n a b)=n := grid_len _ _
  have u : width e=n := Eq.trans ((trade_law _ _).mp ((listing_law _ _ _).mp h).1).1 l
  have v : width d=n := Eq.trans ((trade_law _ _).mp ((listing_law _ _ _).mp k).1).1 l
  apply row_eq (u.trans v.symm)
  intro i hi
  rw [u] at hi
  exact Nat.add_left_cancel (show TwoMore.Base n a b (i+1)+atBin e i=
      TwoMore.Base n a b (i+1)+atBin d i from p (i+1) hi)

theorem realize_law : RealizeLaw := by
  intro r
  let a := chart r
  let b := shifts r
  let n := width r
  let z : View := fun _ => 0
  have endA : a n=0 := past (Nat.le_refl _)
  have rows : TwoMore.Ledger n a b z a z := by
    refine ⟨rfl,?_,rfl,?_,endA⟩
    · intro i hi
      unfold TwoMore.Pad eqN sameN choose addN zero z
      by_cases v : i=n <;> simp [v,endA]
    · intro i _
      change a i=0+a i+0
      omega
  have h : TwoMore.Flows n a b z := ⟨_,_,rows⟩
  have f := (TwoMore.reports_law n a b).mp ⟨z,h⟩
  have l (i) (hi : i≤n) : TwoMore.Base n a b i=0 := by
    have w := (TwoMore.all_law n a b z h).2 i hi
    change 0=TwoMore.Base n a b i+_ at w
    omega
  refine ⟨f,?_⟩
  apply row_eq (show width (stock n a b)=width r from grid_len _ _)
  intro i hi
  have le : i<n := by rw [show width (stock n a b)=n from grid_len _ _] at hi;exact hi
  change chart (stock n a b) i=a i
  rw [source_at f _ (Nat.le_of_lt le)]
  have e : a i=TwoMore.Singles n a b z i :=
    (TwoMore.recover_law _ _ _ _ _ _ i rows (Nat.le_of_lt le)).2
  unfold TwoMore.Room TwoMore.Singles addN successor
  rw [l i (Nat.le_of_lt le),l (i+1) le]
  exact e.symm

end LedgerNumber
