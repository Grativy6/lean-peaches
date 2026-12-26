import RunNames

/-! A quota plan for k+1 disconnected offices. Rank all grants totaling r
    by putting zero first and decrementing a positive first grant. -/
namespace Grants
open RunNames

abbrev Row := List Nat
abbrev Book := Nat → Row
abbrev Selector := Row → Nat
def allRow (p : Row → Prop) := ∀ xs, p xs
def someRow (p : Row → Prop) := ∃ xs, p xs
def allBook (p : Book → Prop) := ∀ f, p f
def someBook (p : Book → Prop) := ∃ f, p f
def someSelector (p : Selector → Prop) := ∃ f, p f
def size (xs : Row) := xs.length
def total (xs : Row) := xs.sum
def eqR (xs ys : Row) := xs = ys
def below : Row → Row → Prop
  | [],[] => True
  | x::xs,y::ys => x ≤ y ∧ below xs ys
  | _,_ => False
def bump : Row → Row
  | [] => []
  | a::xs => (a+1)::xs
def fill (r : Nat) : Row → Row
  | [] => []
  | a::xs => (a + (r - total (a::xs)))::xs
def ways : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 1
  | k+1, r+1 => ways k (r+1) + ways (k+1) r
def grant : Nat → Nat → Book
  | 0,r,_ => [r]
  | k+1,0,_ => List.replicate (k+2) 0
  | k+1,r+1,i =>
    if i < ways k (r+1) then 0::grant k (r+1) i
    else bump (grant (k+1) r (i - ways k (r+1)))
def rankOf : Nat → Nat → Selector
  | 0,_,_ => 0
  | _+1,0,_ => 0
  | _+1,_+1,[] => 0
  | k+1,r+1,0::xs => rankOf k (r+1) xs
  | k+1,r+1,(x+1)::xs => ways k (r+1) + rankOf (k+1) r (x::xs)
def oneSide (p q : Prop) := p ∨ q
def seven := 7
def eight := 8
def nine := 9
def price := 220

def Within : Nat → Nat → Row → Prop :=
fun k r xs => both (eqN (size xs) (successor k)) (leN (total xs) r)

def Full : Nat → Nat → Row → Prop :=
fun k r xs => both (eqN (size xs) (successor k)) (eqN (total xs) r)

def Works : Nat → Nat → Nat → Book → Selector → Prop :=
fun k r m table pick => both (allN (fun i => implies (ltN i m) (Within k r (table i))))
  (allRow (fun xs => implies (Within k r xs)
    (both (ltN (pick xs) m) (below xs (table (pick xs))))))

def Possible : Nat → Nat → Nat → Prop :=
fun k r m => someBook (fun table => someSelector (fun pick => Works k r m table pick))

def ExtendLaw : Prop :=
allN (fun k => allN (fun r => allRow (fun xs => implies (Within k r xs)
  (both (Full k r (fill r xs)) (below xs (fill r xs))))))

def TightLaw : Prop :=
allN (fun k => allN (fun r => allRow (fun xs => allRow (fun ys =>
  implies (Full k r xs) (implies (Within k r ys) (implies (below xs ys) (eqR xs ys)))))))

def DecodeLaw : Prop :=
allN (fun k => allN (fun r => allN (fun i => implies (ltN i (ways k r))
  (both (Full k r (grant k r i)) (eqN (rankOf k r (grant k r i)) i)))))

def EncodeLaw : Prop :=
allN (fun k => allN (fun r => allRow (fun xs => implies (Full k r xs)
  (both (ltN (rankOf k r xs) (ways k r)) (eqR (grant k r (rankOf k r xs)) xs)))))

def BuildLaw : Prop :=
allN (fun k => allN (fun r => Works k r (ways k r) (grant k r)
  (fun xs => rankOf k r (fill r xs))))

def PriceLaw : Prop :=
allN (fun k => allN (fun r => allN (fun m => implies (Possible k r m) (leN (ways k r) m))))

def ExactLaw : Prop :=
allN (fun k => allN (fun r => allN (fun m => iffP (Possible k r m) (leN (ways k r) m))))

def FixedLaw : Prop :=
allN (fun k => allN (fun r => iffP (Possible k r one)
  (oneSide (eqN k zero) (eqN r zero))))

def DeskLaw : Prop :=
both (eqN (ways three nine) price)
  (both (Possible three nine (power eight)) (deny (Possible three nine (power seven))))

private theorem reflexive (xs : Row) : below xs xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨Nat.le_refl _,ih⟩

theorem extend_law : ExtendLaw := by
  intro k r xs h
  obtain ⟨len,b⟩ := h
  cases xs with
  | nil => cases len
  | cons a xs =>
    have l : a + xs.sum ≤ r := by simpa [leN,total] using b
    refine ⟨⟨len,?_⟩,Nat.le_add_right _ _,reflexive xs⟩
    simp [eqN,fill,total]
    omega

private theorem monotone {xs ys : Row} (h : below xs ys) : xs.sum ≤ ys.sum := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    cases ys with
    | nil => cases h
    | cons b ys =>
      simp only [List.sum_cons]
      exact Nat.add_le_add h.1 (ih h.2)

private theorem rigid {xs ys : Row} (h : below xs ys) (e : ys.sum ≤ xs.sum) : xs=ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => cases h
  | cons a xs ih =>
    cases ys with
    | nil => cases h
    | cons b ys =>
      obtain ⟨x,y⟩ := h
      have w := monotone y
      simp only [List.sum_cons] at e
      rw [show a=b by omega,ih y (by omega)]

theorem tight_law : TightLaw := by
  intro k r xs ys f s h
  exact rigid h (Nat.le_trans s.2 (Nat.le_of_eq (Eq.symm f.2)))

private theorem zero_sum (k : Nat) : (List.replicate k 0).sum = (0:Nat) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,List.sum_cons,ih]

private theorem blank (xs : Row) (e : xs.sum=0) : xs = List.replicate xs.length 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.sum_cons] at e
    rw [List.length_cons,List.replicate_succ,show x=0 by omega]
    exact congrArg (List.cons 0) (ih (by omega))

theorem decode_law : DecodeLaw := by
  intro k
  induction k with
  | zero =>
    intro r i hi
    rw [ways] at hi
    change i<1 at hi
    rw [show i=0 by omega,grant,rankOf]
    exact ⟨⟨rfl,by simp [total,eqN]⟩,rfl⟩
  | succ k outer =>
    intro r
    induction r with
    | zero =>
      intro i hi
      change i<ways (k+1) 0 at hi
      rw [ways] at hi
      rw [show i=0 by omega,grant,rankOf]
      exact ⟨⟨List.length_replicate,zero_sum _⟩,rfl⟩
    | succ r inner =>
      intro i b
      change i<ways (k+1) (r+1) at b
      rw [ways] at b
      simp only [grant.eq_3]
      split
      · next low =>
        obtain ⟨⟨len,s⟩,eq⟩ := outer _ i low
        refine ⟨⟨congrArg Nat.succ len,?_⟩,?_⟩
        · simpa [total,eqN] using s
        · rw [rankOf]
          exact eq
      · next high =>
        have room : i-ways k (r+1) < ways (k+1) r := by omega
        have t := inner _ room
        generalize grant (k+1) r (i-ways k (r+1)) = tail at *
        obtain ⟨⟨len,s⟩,eq⟩ := t
        cases tail with
        | nil => cases len
        | cons x xs =>
          unfold eqN at eq
          change (x::xs).sum = r at s
          simp only [List.sum_cons] at s
          refine ⟨⟨len,?_⟩,?_⟩
          · simp [total,bump,eqN];omega
          · unfold eqN
            rw [bump,rankOf,eq]
            omega

theorem encode_law : EncodeLaw := by
  intro k
  induction k with
  | zero =>
    rintro r xs ⟨len,s⟩
    cases xs with
    | nil => cases len
    | cons x xs =>
      cases xs with
      | cons => cases len
      | nil =>
        have e : x = r := by simpa [total,eqN] using s
        rw [e,rankOf,ways,grant]
        exact ⟨Nat.zero_lt_succ _,rfl⟩
  | succ k outer =>
    intro r
    induction r with
    | zero =>
      rintro xs ⟨len,s⟩
      have b := blank xs s
      change xs.length = k+2 at len
      rw [len] at b
      rw [rankOf,ways,grant]
      exact ⟨Nat.zero_lt_succ _,b.symm⟩
    | succ r inner =>
      rintro xs ⟨len,s⟩
      cases xs with
      | nil => cases len
      | cons x ys =>
        have t := Nat.succ.inj (show ys.length+1=k+2 from len)
        change (x::ys).sum=r+1 at s
        rw [List.sum_cons] at s
        cases x with
        | zero =>
          obtain ⟨b,g⟩ := outer (r+1) ys ⟨t,show ys.sum=r+1 by omega⟩
          unfold ltN at b
          rw [rankOf,ways,grant]
          simp only [b,ite_true]
          exact ⟨by unfold ltN;omega,congrArg (List.cons 0) g⟩
        | succ x =>
          have ss : (x::ys).sum=r := by rw [List.sum_cons];omega
          obtain ⟨b,g⟩ := inner (x::ys) ⟨len,ss⟩
          unfold ltN at b
          unfold eqR at g
          rw [rankOf,ways,grant]
          split
          · next e => omega
          · rw [Nat.add_sub_cancel_left,g,bump]
            exact ⟨by unfold ltN;omega,rfl⟩

theorem build_law : BuildLaw := by
  intro k r
  constructor
  · intro i h
    have f := (decode_law k r i h).1
    exact ⟨f.1,Nat.le_of_eq f.2⟩
  · intro xs h
    obtain ⟨full,inc⟩ := extend_law k r xs h
    obtain ⟨b,e⟩ := encode_law k r _ full
    unfold eqR at e
    exact ⟨b,by rw [e];exact inc⟩

theorem price_law : PriceLaw := by
  rintro k r m ⟨table,pick,safe,can⟩
  let tag := fun i => pick (grant k r i)
  have bind (i : Nat) (hi : i < ways k r) :
      tag i < m ∧ grant k r i = table (tag i) := by
    have b := (decode_law k r i hi).1
    obtain ⟨lt,under⟩ := can _ ⟨b.1,Nat.le_of_eq b.2⟩
    exact ⟨lt,tight_law k r _ _ b (safe _ lt) under⟩
  have inj : Separate (ways k r) tag := by
    intro i j hi hj e
    unfold eqN at e
    have v : grant k r i = grant k r j :=
      (bind _ hi).2.trans ((congrArg table e).trans (bind _ hj).2.symm)
    exact Eq.trans (Eq.symm (decode_law k r i hi).2)
      ((congrArg (rankOf k r) v).trans (decode_law k r j hj).2)
  exact (capacity_law _ _).mp
    ⟨tag,fun _ h => (bind _ h).1,(label_law _ _).mpr inj⟩

theorem exact_law : ExactLaw := by
  intro k r m
  constructor
  · exact price_law k r m
  · intro le
    let table := fun i => if i<ways k r then grant k r i else List.replicate (k+1) 0
    obtain ⟨safe,can⟩ := build_law k r
    refine ⟨table, fun xs => rankOf k r (fill r xs),?_,?_⟩
    · intro i _
      unfold table
      split
      · exact safe _ (by assumption)
      · exact ⟨List.length_replicate,by simp [leN,total]⟩
    · intro xs h
      obtain ⟨b,g⟩ := can _ h
      refine ⟨Nat.lt_of_lt_of_le b le,?_⟩
      unfold table
      simp only [show rankOf k r (fill r xs) < ways k r from b,ite_true]
      exact g

private theorem pos (k r : Nat) : 0 < ways k r := by
  induction k with
  | zero => rw [ways];omega
  | succ k ih =>
    induction r with
    | zero => rw [ways];omega
    | succ r inner => rw [ways];omega

theorem fixed_law : FixedLaw := by
  intro k r
  refine Iff.trans (exact_law _ _ _) ?_
  unfold leN oneSide eqN zero one
  cases k <;> cases r <;> rw [ways] <;> first | simp | omega
  next a b => have := pos a (b+1); have := pos (a+1) b; omega

theorem desk_law : DeskLaw := by
  have w : ways three nine = 220 := by
    simp [three,nine,ways]
  refine ⟨w,(exact_law _ _ _).mpr ?_,fun h => ?_⟩
  · rw [w]
    exact show 220 ≤ 256 by decide
  · have v := (exact_law _ _ _).mp h
    rw [w] at v
    exact (show ¬220 ≤ 128 by decide) v

end Grants
