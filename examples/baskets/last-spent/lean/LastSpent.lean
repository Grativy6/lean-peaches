import Palette

/-! A compact side mark, now read wire by wire. A step is specified by
    prefix, suffix and its endpoint outside the once stage. -/
namespace LastSpent
open RunNames Lamp Lamp.Stage Palette

def someTape (p : Tape → Prop) := ∃ xs, p xs
def eqStep (p s q t : Tape) := p = q ∧ s = t
def mulN (a b : Nat) := a*b
def cube (n : Nat) := 3 ^ n
def litNum (x : Bool) : Nat := if x then 1 else 0
def splice : Nat → Nat → Nat → Nat → Prop
  | 0, _, _, z => z = 0
  | n+1, a, b, z => (z%2 = a%2 ∨ z%2 = b%2) ∧ splice n (a/2) (b/2) (z/2)
def fill : Tape → Nat → Tape
  | [], _ => []
  | once::xs, m => once::fill xs m
  | _::xs, m => (if m%2 = 0 then fresh else spent)::fill xs (m/2)
def widthOf : Tape → Nat
  | [] => 0
  | once::xs => widthOf xs
  | _::xs => widthOf xs + 1
def spentSomewhere : Tape → Bool
  | [] => false
  | spent::_ => true
  | _::xs => spentSomewhere xs
def front (x : Stage) (xs : Tape) := x::xs
def ledgers : Nat → List Tape
  | 0 => [[]]
  | k+1 => (ledgers k).map (front fresh) ++ (ledgers k).map (front once) ++
           (ledgers k).map (front spent)
def cards (n : Nat) := (ledgers n).filter spentSomewhere
def present (n : Nat) (x : Tape) := x ∈ cards n
def noRepeat (n : Nat) := (cards n).Nodup
def cardCount (n : Nat) := (cards n).length

def Active : Tape → Tape → Tape :=
fun p s => atCell p once s

def Wires : Nat → Tape → Tape → Tape → Prop :=
fun n a b z => both (either (sameOld z a) (sameOld z b))
  (both (Pick (Visits a) (Visits b) (Visits z)) (splice n (field a) (field b) (field z)))

def Robust : Tape → Stage → Tape → Prop :=
fun p x s => allTape (fun z => implies (eqN (size z) (size (Active p s)))
  (implies (Wires (size z) (Active p s) (atCell p x s) z)
    (either (eqT z (Active p s)) (eqT z (atCell p x s)))))

def RealStep : Tape → Stage → Tape → Prop :=
fun p x s => both (eqB (oldBit x) off) (Robust p x s)

def Position : Tape → Tape → Tape → Prop :=
fun p s z => both (RealStep p fresh s) (eqT z (atCell p spent s))

def MarkLaw : Prop :=
allTape (fun a => both (ltN (field a) (power (size a)))
  (eqN (Assign (size a) a) (addN (mulN (litNum (Visits a)) (power (size a))) (field a))))

def WireLaw : Prop :=
allTape (fun p => allTape (fun s => allStage (fun x => implies (eqB (oldBit x) off)
  (iffP (Robust p x s) (eqN (field (Active p s)) (field (atCell p x s)))))))

def RightLaw : Prop :=
allTape (fun p => allTape (fun s => allStage (fun x => iffP (RealStep p x s)
  (both (eqS x fresh) (eqB (spentSomewhere s) off)))))

def SecondLaw : Prop :=
allTape (fun p => allTape (fun s => deny (Robust p spent s)))

def SendLaw : Prop :=
allTape (fun p => allTape (fun s => allStage (fun x => implies (RealStep p x s)
  (both (eqS x fresh) (present (size (Active p s)) (atCell p spent s))))))

def BackLaw : Prop :=
allN (fun n => allTape (fun z => implies (present n z)
  (someTape (fun p => someTape (fun s => both (eqN (size (Active p s)) n)
    (Position p s z))))))

def UniqueLaw : Prop :=
allTape (fun z => allTape (fun p => allTape (fun s => allTape (fun q => allTape (fun t =>
  implies (Position p s z) (implies (Position q t z) (eqStep p s q t)))))))

def CountLaw : Prop :=
allN (fun n => both (noRepeat n) (eqN (addN (cardCount n) (power n)) (cube n)))

theorem mark_law : MarkLaw := by
  intro x
  refine ⟨(payload_law _).2 x rfl,?_⟩
  unfold eqN Assign addN choose litNum mulN zero
  cases Visits x <;> simp

private theorem sp_same {n a z : Nat} (h : splice n a a z) (b : a < power n) : z = a := by
  unfold power at b
  induction n generalizing z a with
  | zero =>
    change z = 0 at h
    change a < 1 at b
    omega
  | succ n ih =>
    rw [Nat.pow_succ] at b
    obtain ⟨e,d⟩ := h
    have := ih d (by omega)
    omega

private theorem sp_left {n a : Nat} (b : a < power n) (c : Nat) : splice n a c a := by
  unfold power at b
  induction n generalizing a c with
  | zero => exact (show a = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ b))
  | succ n ih =>
    rw [Nat.pow_succ] at b
    exact ⟨.inl rfl, ih (by omega) _⟩

private theorem width_field (xs : Tape) : field xs < power (widthOf xs) := by
  unfold power
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons x xs ih =>
    cases x <;> simp only [field,widthOf] <;> first | exact ih | rw [Nat.pow_succ]; omega

private theorem restore (xs : Tape) (a : Nat) (h : a < power (widthOf xs)) :
    sameOld (fill xs a) xs ∧ field (fill xs a) = a := by
  unfold power at *
  unfold sameOld
  induction xs generalizing a with
  | nil => exact ⟨rfl,show 0 = a by change a < 1 at h; omega⟩
  | cons x xs ih =>
    cases x
    case once =>
      obtain ⟨u,v⟩ := ih _ h
      exact ⟨congrArg (List.cons true) u,v⟩
    all_goals
      simp only [widthOf,Nat.pow_succ] at h
      obtain ⟨u,v⟩ := ih (a/2) (by omega)
      simp only [fill]
      split <;> simp only [List.map_cons,oldBit,u,field,v] <;> exact ⟨trivial,by omega⟩

private theorem old_info {a z : Tape} (e : sameOld z a) :
    size z = size a ∧ Visits z = Visits a := by
  unfold sameOld at e
  induction z generalizing a with
  | nil =>
    cases a with
    | nil => exact ⟨rfl,rfl⟩
    | cons b a => cases e
  | cons x z ih =>
    cases a with
    | nil => cases e
    | cons y a =>
      simp only [List.map_cons,List.cons.injEq] at e
      obtain ⟨l,f⟩ := ih e.2
      refine ⟨congrArg Nat.succ l,?_⟩
      change flipB (oldBit x) (Visits z) = flipB (oldBit y) (Visits a)
      rw [e.1,f]

private theorem width_step (p s : Tape) (x : Stage) (h : oldBit x = false) :
    widthOf (atCell p x s) = widthOf (Active p s) + 1 := by
  unfold Active atCell
  induction p with
  | nil => cases x <;> first | rfl | cases h
  | cons a p ih =>
    cases a <;> simp only [List.cons_append,widthOf,ih]

private theorem old_diff (p s : Tape) (x : Stage) (h : oldBit x = false) :
    ¬ sameOld (Active p s) (atCell p x s) := by
  simp [sameOld,Active,atCell,h]
  rfl

theorem wire_law : WireLaw := by
  intro p s x h
  have len : size (atCell p x s) = size (Active p s) := by simp [size,atCell,Active]
  constructor
  · intro r
    have b := width_field (Active p s)
    have big : field (Active p s) < power (widthOf (atCell p x s)) := by
      rw [width_step p s x h]
      unfold power at *
      rw [Nat.pow_succ]
      omega
    obtain ⟨o,e⟩ := restore (atCell p x s) _ big
    obtain ⟨l,t⟩ := old_info o
    have w : splice (size (fill (atCell p x s) (field (Active p s))))
        (field (Active p s)) (field (atCell p x s)) (field (fill (atCell p x s) (field (Active p s)))) := by
      rw [l,len,e]
      exact sp_left (mark_law (Active p s)).1 _
    rcases r _ (l.trans len) ⟨.inr o,.inr t,w⟩ with k | k
    · exact (old_diff _ _ _ h (Eq.trans (congrArg (List.map oldBit) (Eq.symm k)) o)).elim
    · exact e.symm.trans (congrArg field k)
  · intro e z hz o
    obtain ⟨q,_,w⟩ := o
    unfold eqN at e hz
    rw [hz,←e] at w
    have f := sp_same w (mark_law _).1
    rcases q with q|q
    · exact .inl ((payload_law _).1 _ _ hz rfl q f)
    · exact .inr ((payload_law _).1 _ _ hz len q (f.trans e))

private theorem tail_zero (s : Tape) : field s = 0 ↔ spentSomewhere s = false := by
  induction s with
  | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | cons x s ih =>
    cases x
    · change 2 * field s = 0 ↔ spentSomewhere s = false
      rw [←ih]
      omega
    · exact ih
    · change 2 * field s + 1 = 0 ↔ true = false
      exact ⟨by intro h; omega, fun h => by cases h⟩

private theorem cancel (p a b : Tape) :
    field (p++a) = field (p++b) ↔ field a = field b := by
  induction p with
  | nil => exact Iff.rfl
  | cons x p ih =>
    rw [←ih]
    cases x <;> simp only [List.cons_append,field] <;> omega

theorem right_law : RightLaw := by
  intro p s x
  constructor
  · rintro ⟨h,r⟩
    have eq := (wire_law p s x h).mp r
    have a := (cancel p (once::s) (x::s)).mp eq
    cases x with
    | fresh =>
      change field s = 2 * field s at a
      exact ⟨rfl,(tail_zero s).mp (by omega)⟩
    | once => cases h
    | spent =>
      change field s = 2 * field s + 1 at a
      omega
  · rintro ⟨hx,c⟩
    unfold eqS at hx
    subst x
    refine ⟨rfl,(wire_law p s fresh rfl).mpr ?_⟩
    apply (cancel p (once::s) (fresh::s)).mpr
    change field s = 2 * field s
    rw [(tail_zero s).mpr c]

theorem second_law : SecondLaw := by
  intro p s r
  have k := ((right_law p s spent).mp ⟨rfl,r⟩).1
  cases k

private theorem seen_mem (x : Tape) : spentSomewhere x = true ↔ spent ∈ x := by
  induction x with
  | nil => simp [spentSomewhere]
  | cons a xs ih =>
    cases a <;> simp [spentSomewhere,ih]

private theorem all_mem (x : Tape) (n : Nat) : x ∈ ledgers n ↔ size x = n := by
  unfold size
  induction n generalizing x with
  | zero => simp [ledgers]
  | succ k ih =>
    cases x with
    | nil => simp [ledgers,front]
    | cons b x =>
      cases b <;> simp [ledgers,front,ih]

theorem send_law : SendLaw := by
  intro p s x h
  exact ⟨((right_law p s x).mp h).1,List.mem_filter.mpr ⟨(all_mem _ _).mpr
    (by simp [size,Active,atCell]),(seen_mem _).mpr (by simp [atCell])⟩⟩

private theorem last_split (z : Tape) (h : spent ∈ z) :
    ∃ p s, z = atCell p spent s ∧ spentSomewhere s = false := by
  induction z with
  | nil => cases h
  | cons x z ih =>
    cases b : spentSomewhere z with
    | true =>
      obtain ⟨p,s,e,t⟩ := ih ((seen_mem _).mp b)
      exact ⟨x::p,s,by rw [e]; rfl,t⟩
    | false =>
      rcases List.mem_cons.mp h with e|m
      · exact ⟨[],z,by rw [e]; rfl,b⟩
      · exact (Bool.noConfusion (b.symm.trans ((seen_mem _).mpr m)))

theorem back_law : BackLaw := by
  intro n z h
  obtain ⟨e,y⟩ := List.mem_filter.mp h
  obtain ⟨p,s,k,f⟩ := last_split z ((seen_mem z).mp y)
  have len := (all_mem _ _).mp e
  subst z
  exact ⟨p,s,by simpa [Active,atCell,size,eqN] using len,
    (right_law p s fresh).mpr ⟨rfl,f⟩,rfl⟩

private theorem last_unique (p s q t : Tape) (e : atCell p spent s = atCell q spent t)
    (h : spentSomewhere s = false) (g : spentSomewhere t = false) :
    p = q ∧ s = t := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => exact ⟨rfl,(List.cons.inj e).2⟩
    | cons b q =>
      have k : s = atCell q spent t := (List.cons.inj e).2
      have u := (seen_mem s).mpr (by simp [k,atCell])
      rw [h] at u
      cases u
  | cons a p ih =>
    cases q with
    | nil =>
      have k : t = atCell p spent s := (List.cons.inj e.symm).2
      have u := (seen_mem t).mpr (by simp [k,atCell])
      rw [g] at u
      cases u
    | cons b q =>
      have k := ih q (List.cons.inj e).2
      exact ⟨by rw [(List.cons.inj e).1,k.1],k.2⟩

theorem unique_law : UniqueLaw := by
  intro z p s q t a b
  exact last_unique p s q t (Eq.trans (Eq.symm a.2) b.2)
    ((right_law p s fresh).mp a.1).2 ((right_law q t fresh).mp b.1).2

private theorem no_repeats (n : Nat) : (ledgers n).Nodup := by
  induction n with
  | zero => simp [ledgers]
  | succ k ih =>
    have h (x : Stage) : ((ledgers k).map (front x)).Nodup :=
      List.Pairwise.map (front x) (fun _ _ ne e => ne (List.cons.inj e).2) ih
    rw [ledgers, List.nodup_append,List.nodup_append]
    refine ⟨⟨h _,h _,?_⟩,h _,?_⟩
    · simp [front]
    · intro a ha b hb
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
      rcases List.mem_append.mp ha with e | e <;>
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp e <;> simp [front]

private theorem sizes (n : Nat) :
    (ledgers n).length = 3^n ∧ (cards n).length + 2^n = 3^n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    have a : (spentSomewhere ∘ front fresh) = spentSomewhere := rfl
    have b : (spentSomewhere ∘ front once) = spentSomewhere := rfl
    have c : (spentSomewhere ∘ front spent) = fun _ => true := rfl
    unfold cards at *
    have af (xs : List Tape) : xs.filter (fun _ => true) = xs := by
      induction xs <;> simp_all only [List.filter_nil,List.filter_cons,ite_true]
    simp only [ledgers,List.length_append,List.length_map,List.filter_append,List.filter_map,
      a,b,c,af,Nat.pow_succ]
    constructor <;> omega

theorem count_law : CountLaw := by
  intro n
  exact ⟨List.Pairwise.filter _ (no_repeats n),(sizes n).2⟩

end LastSpent
