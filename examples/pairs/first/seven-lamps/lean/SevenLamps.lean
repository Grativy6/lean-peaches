import ElevenSwaps
import ThirteenSwaps

/-! Compare only the stated divisor candidates. Overflow at an allowed
row must pay for an additional report bit. Indices start at zero. -/
namespace SevenLamps
open Window.K Window.Warning
set_option maxRecDepth 16384
set_option maxHeartbeats 15000000
set_option Elab.async false

abbrev Panel := List Nat
def bound (k : Nat) := if k=11 then 332640 else 360360
def target (k : Nat) := 2*k+1
def allowed (k : Nat) := k=11 ∨ k=13
def candidate (k n : Nat) := target k ≤ n ∧ n+1 ∣ bound k
def sample (k n : Nat) := (along n k).2
def lamps (k n : Nat) := (List.range 18).filter (sample k n).testBit
def sees (xs ys : Panel) := ∃ i ∈ xs, i ∈ ys
def valid (p : Panel) := ∀ i ∈ p, i < 18
def works (p : Panel) := valid p ∧ ∀ k n, allowed k → candidate k n →
  (¬sees p (lamps k n) ↔ Extra n k)
def rows (k : Nat) :=
  (List.range 601).flatMap fun d =>
    if 0 < d ∧ d ∣ bound k ∧ d ≤ bound k / d then
      [d,bound k / d].filter (fun x => decide (target k < x))
    else []
def roster (k total : Nat) :=
  (rows k).length=total ∧ (rows k).Nodup ∧ ∀ n, candidate k n ↔ n+1 ∈ rows k
def identifies := Identifies
def shared (b : Nat) :=
  ∀ k n, allowed k → candidate k n →
    (sample k n % 2^b = 2^22 % 2^b ∨ sample k n % 2^b = 2^26 % 2^b) → n = target k
def allN (p : Nat → Prop) := ∀ n, p n
def allPanels (p : Panel → Prop) := ∀ x, p x
def both (p q : Prop) := p ∧ q
def iffP (p q : Prop) := p ↔ q
def given (p q : Prop) := p → q
def eqN (n m : Nat) := n=m
def leN (n m : Nat) := n≤m
def widthCost (n k : Nat) := Extra n k
def full (n k : Nat) := k<n ∧ ∃ b, ways n k = 2^b
def panel := [3,5,8,9,11,13,17]
def lengthP (p : Panel) := p.length
def subsetP (p q : Panel) := p ⊆ q
def shortlist : List (Nat × Nat) := [
  (11,4619),(11,791),(13,461),(13,359),(11,10079),(11,3695),(13,2573),(11,87),
  (11,263),(13,1539),(13,923),(13,71),(13,615),(13,5004),(11,12319),(13,29),
  (11,659),(11,6929),(13,2001),(13,285),(11,1583),(13,139),(11,188),(13,89)]

def readAt (k n i : Nat) := (sample k n).testBit i
def label (k n : Nat) := if n=target k then k else 0
def fits23 (p : Panel) := ∀ i ∈ p, i < 23
def resolves (p : Panel) := fits23 p ∧
  ∀ k n j, allowed k → candidate k n → allowed j →
    (∀ i ∈ p, readAt k n i = readAt j (target j) i) → k=j ∧ n=target k
def eight := 22 :: panel

inductive Tree
  | leaf (answer : Nat)
  | ask (i : Nat) (low high : Tree)
open Tree
def legal : Tree → Prop
  | leaf _ => True
  | ask i l r => i < 23 ∧ legal l ∧ legal r
def depth : Tree → Nat
  | leaf _ => 0
  | ask _ l r => max (depth l) (depth r) + 1
def eval : Tree → (Nat → Bool) → Nat
  | leaf z, _ => z
  | ask i l r, f => if f i then eval r f else eval l f
def solves (t : Tree) := legal t ∧
  ∀ k n, allowed k → candidate k n → eval t (readAt k n) = label k n
def path : Panel → Nat → Tree
  | [],k => leaf k
  | i::is,k => ask i (path is k) (leaf 0)
def smart := ask 22 (path [12,13,15,19,20] 13) (path [12,18,19,20,21] 11)
def allTrees (p : Tree → Prop) := ∀ t, p t
def falseAlarm (k n : Nat) :=
  ¬candidate k n ∧ ¬widthCost n k ∧ ¬sees panel (lamps k n)

def PowerLaw : Prop :=
  allN (fun n => allN (fun k => iffP (widthCost n k) (full n k)))

def OddLaw : Prop :=
  allN (fun n =>
    both (iffP (widthCost n 5) (eqN n 11))
      (both (iffP (widthCost n 7) (eqN n 15)) (iffP (widthCost n 9) (eqN n 19))))

def ElevenLaw : Prop :=
  allN (fun n => iffP (widthCost n 11) (eqN n 23))

def ThirteenLaw : Prop :=
  allN (fun n => iffP (widthCost n 13) (eqN n 27))

def GateLaw : Prop :=
  allN (fun k => allN (fun n => given (allowed k)
    (given (widthCost n k) (candidate k n))))

def RosterLaw : Prop :=
  both (roster 11 173) (roster 13 171)

def TwelveLaw : Prop :=
  allN (fun b => iffP (identifies b) (leN 12 b))

def SharedLaw : Prop :=
  allN (fun b => iffP (shared b) (leN 18 b))

def PanelLaw : Prop :=
  works panel

def UniqueLaw : Prop :=
  allPanels (fun p => given (works p) (given (leN (lengthP p) 7)
    (both (eqN (lengthP p) 7) (both (subsetP panel p) (subsetP p panel)))))

def EightLaw : Prop :=
  both (resolves eight) (both (eqN (lengthP eight) 8)
    (allPanels (fun p => given (resolves p) (leN 8 (lengthP p)))))

def SixLaw : Prop :=
  both (solves smart) (both (eqN (depth smart) 6)
    (allTrees (fun t => given (solves t) (leN 6 (depth t)))))

def OutsideLaw : Prop :=
  both (falseAlarm 11 91) (falseAlarm 13 74)

theorem power_law : PowerLaw := by
  intro n k
  exact power_iff n k

theorem odd_law : OddLaw := by
  intro n
  exact ⟨five_iff n,seven_iff n,nine_iff n⟩

theorem eleven_law : ElevenLaw := by
  intro n
  exact eleven_iff n

theorem thirteen_law : ThirteenLaw := by
  intro n
  exact thirteen_iff n

theorem gate_law : GateLaw := by
  rintro k n (e|e) h <;> subst k
  · have u := (eleven_test n).mp h
    exact ⟨u.1,u.2.1⟩
  · have d := Odd.compact_divisor 6 n (by decide) h
    rw [thirteen_limit.2.2.2.2.2.1] at d
    exact ⟨lower_half _ _ h,d⟩

theorem twelve_law : TwelveLaw := by
  intro b
  exact twelve_bits_iff b

theorem small_pair {k x y : Nat} (x0 : target k < x) (y0 : 0 < y)
    (E : bound k = x*y) : x ∈ rows k := by
  have upper : bound k ≤ 360360 := by unfold bound; split <;> decide
  have x1 : 0 < x := by omega
  have pick (i j : Nat) (l : 0<i) (u : i≤j) (prod : bound k=i*j) (name : x=i ∨ x=j) :
      x ∈ rows k := by
    have small : i < 601 := by
      by_cases t : i<601
      · exact t
      have e : 601*601≤i*j := Nat.mul_le_mul (by omega) (by omega)
      omega
    have q : bound k/i=j := by rw [prod,Nat.mul_comm i j,Nat.mul_div_cancel _ l]
    refine List.mem_flatMap.mpr ⟨i,List.mem_range.mpr small,?_⟩
    have e : i ∣ bound k := ⟨j,prod⟩
    simp [l,e,q,u,x0,name]
  by_cases le : x≤y
  · exact pick x y x1 le E (Or.inl rfl)
  · exact pick y x y0 (by omega) (E.trans (Nat.mul_comm _ _)) (Or.inr rfl)

theorem list_iff (k n : Nat) : candidate k n ↔ n+1 ∈ rows k := by
  constructor
  · rintro ⟨low,h⟩
    obtain ⟨y,e⟩ := h
    have p : 0 < bound k := by unfold bound; split <;> decide
    exact small_pair (by omega) (Nat.pos_of_mul_pos_left (e ▸ p)) e
  · intro h
    obtain ⟨d,_,w⟩ := List.mem_flatMap.mp h
    split at w
    · rename_i ok
      obtain ⟨pos,dv,_⟩ := ok
      obtain ⟨l,g⟩ := List.mem_filter.mp w
      have eq : target k < n+1 := of_decide_eq_true g
      refine ⟨by omega,?_⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false] at l
      rcases l with e|e
      · exact e.symm ▸ dv
      · rw [e]
        exact ⟨d,(Nat.div_mul_cancel dv).symm⟩
    · contradiction

theorem roster_law : RosterLaw := by
  exact ⟨⟨by decide +kernel,by decide +kernel,list_iff 11⟩,
    by decide +kernel,by decide +kernel,list_iff 13⟩

theorem read_count (k n : Nat) : sample k n = ways n k := by
  simp only [sample,along_exact]

theorem answer {k n : Nat} (h : allowed k) : widthCost n k ↔ n=target k := by
  rcases h with rfl|rfl
  · exact eleven_law n
  · exact thirteen_law n

def finds (k x : Nat) :=
  (x == target k + 1) || (lamps k (x-1)).any (fun i => panel.contains i)

theorem checked {k : Nat} (h : allowed k) : (rows k).all (finds k) = true := by
  rcases h with rfl|rfl <;> decide +kernel

theorem winners_dark {k : Nat} (h : allowed k) : lamps k (target k) = [] := by
  rcases h with rfl|rfl <;> decide +kernel

theorem panel_law : PanelLaw := by
  refine ⟨?_,fun k n a c => ?_⟩
  · intro i hi
    simp [panel] at hi
    omega
  change ¬sees panel (lamps k n) ↔ widthCost n k
  rw [answer a]
  constructor
  · intro no
    have result := List.all_eq_true.mp (checked a) (n+1) ((list_iff _ _).mp c)
    unfold finds at result
    rw [Bool.or_eq_true,beq_iff_eq,List.any_eq_true] at result
    rcases result with e|⟨i,l,g⟩
    · omega
    · exact False.elim (no ⟨i,List.contains_iff_mem.mp g,l⟩)
  · rintro rfl
    rw [winners_dark a]
    rintro ⟨i,_,x⟩
    contradiction

theorem suffix18 {k n : Nat} (a : allowed k) (c : candidate k n)
    (z : sample k n % 2^18 = 0) : n = target k := by
  apply (answer a).mp
  apply (panel_law.2 k n a c).mp
  rintro ⟨i,m,h⟩
  have o := (List.mem_filter.mp h).2
  have p := panel_law.1 i m
  have bad := congrArg (fun j => Nat.testBit j i) z
  rw [Nat.testBit_mod_two_pow] at bad
  simp [p,o] at bad

theorem shared_law : SharedLaw := by
  intro b
  constructor
  · intro h
    change 18 ≤ b
    by_cases enough : 18 ≤ b
    · exact enough
    have at17 : sample 11 791 % 2^17 = 2^22 % 2^17 := by decide +kernel
    have a := Nat.pow_dvd_pow 2 (show b≤17 by omega)
    have w := congrArg (· % 2^b) at17
    rw [Nat.mod_mod_of_dvd _ a,Nat.mod_mod_of_dvd _ a] at w
    exact False.elim ((by decide : 791 ≠ 23)
      (h 11 791 (Or.inl rfl) (by unfold candidate target bound;decide +kernel) (Or.inl w)))
  · intro h k n a c w
    apply suffix18 a c
    have d := Nat.pow_dvd_pow 2 (show 18≤b from h)
    rcases w with e|e
    · have t := congrArg (· % 2^18) e
      rw [Nat.mod_mod_of_dvd _ d,Nat.mod_mod_of_dvd _ d] at t
      exact t
    · have t := congrArg (· % 2^18) e
      rw [Nat.mod_mod_of_dvd _ d,Nat.mod_mod_of_dvd _ d] at t
      exact t

/- For any solution of size at most fuel, some position in the next
obstruction must be selected. Remove the rows it already separates and
account for that one choice. No assumptions on the order of the panel. -/
def covers (p : Panel) (cs : List Panel) := ∀ c∈cs, sees p c
def audit : Nat → Panel → List Panel → Bool
  | _,need,[] => need.isEmpty
  | 0,_,_::_ => true
  | k+1,need,c::cs => c.all fun i =>
      audit k (need.erase i) (cs.filter fun r => !r.contains i)

theorem audit_sound (k : Nat) (need : Panel) (cs : List Panel) (p : Panel)
    (h : audit k need cs=true) (b : p.length≤k) (ok : covers p cs) : need ⊆ p := by
  induction k generalizing need cs p with
  | zero =>
    cases cs with
    | nil =>
      have := List.isEmpty_iff.mp h
      simp [this]
    | cons c tail =>
      obtain ⟨i,hi,_⟩ := ok c (by simp)
      have := List.length_pos_of_mem hi
      omega
  | succ k ih =>
    cases cs with
    | nil =>
      have := List.isEmpty_iff.mp h
      simp [this]
    | cons c tail =>
      obtain ⟨i,member,coversC⟩ := ok c (by simp)
      have next := List.all_eq_true.mp h i coversC
      let todo := tail.filter (fun r => !r.contains i)
      have fewer : (p.erase i).length≤k := by rw [List.length_erase_of_mem member];omega
      have rest : covers (p.erase i) todo := by
        intro r u
        obtain ⟨hr,miss⟩ := List.mem_filter.mp u
        have absent : i ∉ r := by simpa using miss
        obtain ⟨v,inP,inR⟩ := ok r (List.mem_cons_of_mem _ hr)
        have ne : v ≠ i := fun eq => absent (eq ▸ inR)
        exact ⟨v,(List.mem_erase_of_ne ne).mpr inP,inR⟩
      have sub := ih (need.erase i) todo (p.erase i) next fewer rest
      intro x hx
      by_cases e : x=i
      · exact e.symm ▸ member
      · exact (List.mem_erase_of_ne e).mp (sub ((List.mem_erase_of_ne e).mpr hx))

def rowOK (r : Nat × Nat) : Bool :=
  decide (r.1=11 ∨ r.1=13) && decide (target r.1 ≤ r.2 ∧ r.2+1 ∣ bound r.1) &&
    decide (r.2 ≠ target r.1)
def clauses := shortlist.map (fun p => lamps p.1 p.2)

theorem live_rivals {p : Panel} (h : works p) : covers p clauses := by
  have checkedRows : shortlist.all rowOK=true := by decide +kernel
  intro c hc
  obtain ⟨⟨k,n⟩,m,rfl⟩ := List.mem_map.mp hc
  have t := List.all_eq_true.mp checkedRows _ m
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq] at t
  have a : allowed k := t.1.1
  apply Classical.byContradiction
  intro miss
  exact t.2 ((answer a).mp ((h.2 k n a t.1.2).mp miss))

theorem forced : audit 7 panel clauses = true := by decide +kernel

theorem fill {p q : Panel} (distinct : q.Nodup) (inc : q ⊆ p) (l : p.length ≤ q.length) :
    p.Perm q := by
  induction q generalizing p with
  | nil =>
    have : p=[] := List.length_eq_zero_iff.mp (by simpa using l)
    simp [this]
  | cons a q ih =>
    have m := inc (List.mem_cons_self (a:=a) (l:=q))
    obtain ⟨ne,tail⟩ := List.nodup_cons.mp distinct
    have s : q ⊆ p.erase a := by
      intro j hj
      have ja : j≠a := fun e => ne (e ▸ hj)
      exact (List.mem_erase_of_ne ja).mpr (inc (List.mem_cons_of_mem _ hj))
    have size : (p.erase a).length≤q.length := by
      rw [List.length_erase_of_mem m]
      rw [List.length_cons] at l
      omega
    exact (List.perm_cons_erase m).trans ((ih tail s size).cons a)

theorem unique_law : UniqueLaw := by
  intro p h small
  have inc := audit_sound 7 panel clauses p forced small (live_rivals h)
  have perm := fill (q:=panel) (p:=p) (by decide) inc small
  exact ⟨perm.length_eq,inc,perm.subset⟩

/- A second job. Return 0 for no warning, or name the paying
allowance. All inspections here use positions 0 through 22. -/
def wideLamp (k n : Nat) := (List.range 22).filter (readAt k n)
def mixed : List (Nat × Nat) := [
  (11,791),(11,9239),(11,10079),(13,125),(13,5004),(11,83159),(13,40039),
  (13,1539),(11,839),(11,6929),(13,155),(13,8007),(11,71),(11,1119),
  (13,2573),(11,69),(13,923),(13,12011),(11,3695),(11,263),(11,503),
  (13,461),(13,51479),(13,263),(13,1364),(11,287),(13,615),(11,12319),
  (11,239),(13,29),(13,2771),(13,2001),(13,1286),(13,59),(13,90089),
  (13,1091),(11,188),(13,209),(11,26),(13,116)]
def cold : List (Nat × Nat) := [
  (11,9239),(13,5004),(11,83159),(13,40039),(13,1539),(11,87),(11,71),
  (11,69),(11,263),(13,263),(11,59),(13,1979),(13,395),(13,615),
  (11,12319),(13,2771),(11,110879),(11,395),(13,90089),(11,5543),(13,43)]
def obligations (xs : List (Nat × Nat)) := [22] :: xs.map (fun r => wideLamp r.1 r.2)

theorem fixed_tests : audit 7 [23] (obligations mixed) = true ∧ mixed.all rowOK = true :=
  by decide +kernel
theorem branch_tests : audit 5 [23] (obligations cold) = true ∧
    cold.all (fun r => rowOK r && !readAt r.1 r.2 22) = true := by decide +kernel

theorem record_bit {k : Nat} (a : allowed k) {i : Nat} (lo : i<23) :
    readAt k (target k) i = (decide (k=11) && decide (i=22)) := by
  unfold readAt
  rw [read_count, target,(odd_half k).1,Nat.testBit_two_pow]
  rcases a with rfl|rfl <;> simp <;> omega

theorem in_gate {k : Nat} (a : allowed k) : candidate k (target k) := by
  rcases a with rfl|rfl <;> unfold candidate bound target <;> decide

theorem requirements (p : Panel) (xs : List (Nat × Nat)) (head : 22∈p)
    (good : ∀ k n, (k,n)∈xs → sees p (wideLamp k n)) : covers p (obligations xs) := by
  intro c h
  rcases List.mem_cons.mp h with e|m
  · exact ⟨22, head, by simp [e]⟩
  obtain ⟨⟨k,n⟩,r,rfl⟩ := List.mem_map.mp m
  exact good k n r

theorem fixed_cover {p : Panel} (h : resolves p) : covers p (obligations mixed) := by
  have start : 22 ∈ p := by
    apply Classical.byContradiction
    intro absent
    have a : allowed 11 := Or.inl rfl
    have b : allowed 13 := Or.inr rfl
    have D := h.2 11 _ 13 a (in_gate a) b (fun i hi => by
      rw [record_bit a (h.1 i hi),record_bit b (h.1 i hi)]
      have ne : i≠22 := fun e => absent (e ▸ hi)
      simp [ne])
    exact (by decide : 11≠13) D.1
  apply requirements p mixed start
  intro k n m
  have t := List.all_eq_true.mp fixed_tests.2 _ m
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq] at t
  apply Classical.byContradiction
  intro miss
  let j := if readAt k n 22 then 11 else 13
  have a : allowed j := by unfold j allowed;split <;> simp
  apply t.2
  apply (h.2 k n j t.1.1 t.1.2 a _).2
  intro i hi
  have lt := h.1 i hi
  rw [record_bit a lt]
  by_cases z : i=22
  · subst i
    cases g : readAt k n 22 <;> simp [j,g]
  have neg : readAt k n i=false := by
    cases e : readAt k n i
    · rfl
    · exact (miss ⟨i,hi,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),e⟩⟩).elim
  simp [z,neg]

theorem fixed_plan : resolves eight := by
  refine ⟨?_,?_⟩
  · intro i hi
    simp [eight,panel] at hi
    omega
  intro k n j a c b eq
  have no : ¬sees panel (lamps k n) := by
    rintro ⟨u,hu,t⟩
    have lo := panel_law.1 u hu
    have W := eq u (List.mem_cons_of_mem _ hu)
    rw [record_bit b (by omega)] at W
    have z : readAt k n u=true := (List.mem_filter.mp t).2
    simp [show u≠22 by omega,z] at W
  have H := (answer a).mp ((panel_law.2 k n a c).mp no)
  subst n
  have T := eq 22 (by simp [eight])
  rw [record_bit a (by decide),record_bit b (by decide)] at T
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> simp_all

theorem eight_law : EightLaw := by
  refine ⟨fixed_plan,rfl,?_⟩
  intro p h
  change 8≤p.length
  by_cases bad : p.length≤7
  · have e := audit_sound 7 [23] _ p fixed_tests.1 bad (fixed_cover h)
    have w := h.1 23 (e (by simp))
    omega
  omega

def zeroPath : Tree → Panel
  | leaf _ => []
  | ask i l _ => i::zeroPath l

theorem zeros (t : Tree) (l : legal t) :
    fits23 (zeroPath t) ∧ (zeroPath t).length ≤ depth t := by
  induction t with
  | leaf z => simp [fits23,zeroPath,depth]
  | ask i a b ha _ =>
    obtain ⟨ok,n⟩ := ha l.2.1
    constructor
    · intro j m
      rcases List.mem_cons.mp m with e|r
      · exact e.symm ▸ l.1
      exact ok j r
    · rw [zeroPath,List.length_cons,depth]
      exact Nat.succ_le_succ (Nat.le_trans n (Nat.le_max_left _ _))

theorem replay (t : Tree) (f : Nat → Bool)
    (h : ∀ i ∈ zeroPath t, f i=false) : eval t f=eval t (fun _ => false) := by
  induction t with
  | leaf _ => rfl
  | ask i a b ha _ =>
    have atTop := h i (by simp [zeroPath])
    simp only [eval,atTop,Bool.false_eq_true,ite_false]
    exact ha (fun j m => h j (List.mem_cons_of_mem i m))

theorem rejection {t : Tree} (h : solves t) {k n} (a : allowed k) (c : candidate k n)
    (bad : label k n ≠ 13) : ∃ i ∈ zeroPath t, readAt k n i=true := by
  apply Classical.byContradiction
  intro none
  have quiet : ∀ i∈zeroPath t, readAt k n i=false := by
    intro i m
    cases e : readAt k n i
    · rfl
    · exact (none ⟨i,m,e⟩).elim
  have t13 : allowed 13 := Or.inr rfl
  have win : ∀ i∈zeroPath t, readAt 13 (target 13) i=false := by
    intro i m
    rw [record_bit t13 ((zeros t h.1).1 i m)]
    rfl
  have two := h.2 13 _ t13 (in_gate t13)
  rw [replay _ _ win] at two
  apply bad
  rw [← h.2 k n a c,replay t _ quiet,two]
  simp [label]

theorem branch_cover {t : Tree} (h : solves t) : covers (zeroPath t) (obligations cold) := by
  have start : 22∈zeroPath t := by
    have a : allowed 11 := Or.inl rfl
    obtain ⟨i,m,v⟩ := rejection h a (in_gate a) (by simp [label])
    rw [record_bit a ((zeros t h.1).1 i m)] at v
    simp at v
    exact v ▸ m
  apply requirements _ _ start
  intro k n m
  have e := List.all_eq_true.mp branch_tests.2 _ m
  simp only [Bool.and_eq_true,rowOK,decide_eq_true_eq,Bool.not_eq_true'] at e
  obtain ⟨i,j,v⟩ := rejection h (k:=k) (n:=n) e.1.1.1 e.1.1.2 (by simp [label,e.1.2])
  have lo := (zeros t h.1).1 _ j
  have ne : i≠22 := by intro u; subst i; simp [v] at e
  exact ⟨i,j,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),v⟩⟩

def fresh (k x : Nat) :=
  eval smart (readAt k (x-1)) == label k (x-1)

theorem smart_run : solves smart := by
  refine ⟨by simp [smart,path,legal],?_⟩
  intro k n a c
  have test : (rows k).all (fresh k)=true := by rcases a with rfl|rfl <;> decide +kernel
  have e := List.all_eq_true.mp test (n+1) ((list_iff _ _).mp c)
  simpa [fresh] using e

theorem six_law : SixLaw := by
  refine ⟨smart_run,rfl,?_⟩
  intro t h
  have ⟨fits,l⟩ := zeros t h.1
  change 6 ≤ depth t
  by_cases bad : depth t ≤ 5
  · have z := audit_sound 5 [23] _ _ branch_tests.1 (Nat.le_trans l bad) (branch_cover h)
    have w := fits 23 (z (by simp))
    omega
  omega

theorem outside_law : OutsideLaw := by
  have missed (k n : Nat) (h : panel.any (fun j => (lamps k n).contains j) = false) :
      ¬sees panel (lamps k n) := by
    rintro ⟨j,m,r⟩
    have eq : panel.any (fun j => (lamps k n).contains j) = true :=
      List.any_eq_true.mpr ⟨j,m,List.contains_iff_mem.mpr r⟩
    rw [eq] at h
    contradiction
  exact ⟨⟨by unfold candidate bound target; decide +kernel,
    fun t => (by decide : 91 ≠ 23) ((eleven_law 91).mp t), missed 11 91 (by decide +kernel)⟩,
    ⟨by unfold candidate bound target; decide +kernel,
    fun t => (by decide : 74 ≠ 27) ((thirteen_law 74).mp t), missed 13 74 (by decide +kernel)⟩⟩

end SevenLamps
