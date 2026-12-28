import Bill
namespace Calls
open RunNames Parcel OneStep

def six := 6
structure Strip where
  lo : Nat
  hi : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat

abbrev Plan := Nat → Strip
def mk := Strip.mk
def pick (t i : Nat) (x y : Strip) := if t=i then x else y
def orP (p q : Prop) := p ∨ q
def groupOf (i : Nat) := if 15≤i ∧ i≤27 then i-14 else 0
def truth (p : Plan) : Panel := fun t i => decide ((p t).lo≤i ∧ i≤(p t).hi)
def ask (p : Plan) : Panel := fun t i =>
  let r := p t
  let k := groupOf i
  decide ((r.a≤k ∧ k≤r.b) ∨ (r.c≤k ∧ k≤r.d))
def afford (lists calls : Nat) :=
  ∃ n, n≤lists ∧ ∃ f q, recorded reserve reserve 42 n f ∧
    reliable reserve reserve 42 n 14 f q ∧ bill n q ≤ calls

def Short : Plan :=
fun t =>
  pick t zero (mk 20 27 0 13 1 0) (
  pick t one (mk 15 23 0 5 6 13) (
  pick t two (mk 18 25 1 5 10 13) (
  pick t three (mk 16 21 1 2 6 9) (
  pick t four (mk 17 18 1 3 4 5) (
  pick t five (mk 21 22 6 7 8 9) (mk 25 26 10 11 12 13))))))

def Cheap : Plan :=
fun t =>
  pick t zero (mk 15 27 0 13 1 0) (
  pick t one (mk 23 27 1 13 1 0) (
  pick t two (mk 19 25 1 8 9 13) (
  pick t three (mk 17 20 1 4 5 8) (
  pick t four (mk 25 26 9 11 12 13) (
  pick t five (mk 16 17 1 2 3 4) (
  pick t six (mk 20 21 5 6 7 8) (mk 24 24 9 10 1 0)))))))

def ShortLaw : Prop :=
both (recorded reserve reserve fortyTwo seven (truth Short))
  (both (Detect fortyTwo fifteen fifteen seven (truth Short) (ask Short))
    (eqN (bill seven (ask Short)) hundredFourteen))

def CheapLaw : Prop :=
both (recorded reserve reserve fortyTwo eight (truth Cheap))
  (both (Detect fortyTwo fifteen fifteen eight (truth Cheap) (ask Cheap))
    (eqN (bill eight (ask Cheap)) ninetyTwo))

def ExactPriceLaw : Prop :=
allN (fun n => allN (fun c =>
   iffP (afford n c)
     (orP (both (leN seven n) (leN hundredFourteen c))
       (both (leN eight n) (leN ninetyTwo c)))))

def CostLaw : Prop :=
allN (fun c =>
  both (iffP (afford seven c) (leN hundredFourteen c))
    (iffP (afford eight c) (leN ninetyTwo c)))

def each : Nat → (Nat → Bool) → Bool
  | 0,_ => true
  | n+1,p => each n p && p n
def found : Nat → (Nat → Bool) → Bool
  | 0,_ => false
  | n+1,p => found n p || p n
def real (p : Plan) (n : Nat) :=
  each n (fun t => decide (15≤(p t).lo ∧ (p t).lo≤(p t).hi ∧ (p t).hi≤27))
def checks (p : Plan) (n : Nat) := each 13 (fun k => each 43 (fun j =>
  let i := 15+k
  i==j || found n (fun t => ask p t i && ask p t j && !(truth p t i == truth p t j))))
theorem at_each {n : Nat} {p : Nat → Bool} (h : each n p=true) (i : Nat) (l : i<n) :
    p i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
    by_cases e : i=n
    · exact e.symm ▸ v
    · exact ih u (by omega)

theorem if_found {n : Nat} {p : Nat → Bool} (h : found n p=true) :
    ∃ t,t<n ∧ p t=true := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp h with u|v
    · obtain ⟨i,l,x⟩ := ih u
      exact ⟨i,by omega,x⟩
    · exact ⟨n,by omega,v⟩

theorem realize (p : Plan) (n : Nat) (h : real p n=true) : recorded reserve reserve 42 n (truth p) := by
  intro t l
  unfold real at h
  have ok : 15≤(p t).lo ∧ (p t).lo≤(p t).hi ∧ (p t).hi≤27 :=
    of_decide_eq_true (at_each h t l)
  obtain ⟨xs,len,x⟩ := window fixed_law fixed_law 42 (p t).lo (p t).hi ok.1 ok.2.1
     (show (p t).hi+15≤42 by omega)
  refine ⟨xs,len,?_⟩
  intro i
  rw [x]; simp [truth]

theorem confirm (p : Plan) (n : Nat) (h : checks p n=true) :
    Detect 42 15 15 n (truth p) (ask p) := by
  intro i j live cap ne
  change 15≤i ∧ i+15≤42 at live
  change j≤42 at cap
  change i≠j at ne
  unfold checks at h
  have e := at_each (at_each h (i-15) (by omega)) j (by omega)
  simp only [show 15+(i-15)=i by omega,beq_eq_false_iff_ne.mpr ne,Bool.false_or] at e
  obtain ⟨t,l,hit⟩ := if_found e
  simp only [Bool.and_eq_true_iff,Bool.not_eq_true',beq_eq_false_iff_ne] at hit
  exact ⟨t,l,hit.1.1,hit.1.2,hit.2⟩

set_option maxRecDepth 3000
set_option maxHeartbeats 2000000

theorem short_law : ShortLaw :=
  ⟨realize Short 7 (by decide +kernel),confirm Short 7 (by decide +kernel),
   show bill 7 (ask Short)=114 by decide +kernel⟩
theorem cheap_law : CheapLaw :=
  ⟨realize Cheap 8 (by decide +kernel),confirm Cheap 8 (by decide +kernel),
   show bill 8 (ask Cheap)=92 by decide +kernel⟩

theorem exact_price_law : ExactPriceLaw := by
  intro n c
  change afford n c ↔ (7≤n ∧ 114≤c) ∨ (8≤n ∧ 92≤c)
  constructor
  · rintro ⟨j,l,f,q,realF,ok,budget⟩
    have h : 7≤j ∧ 92≤bill j q ∧ (j≤7 → 114≤bill j q) := port_law j f q realF ok
    by_cases e : j≤7
    · exact Or.inl ⟨by omega,Nat.le_trans (h.2.2 e) budget⟩
    · exact Or.inr ⟨by omega,Nat.le_trans h.2.1 budget⟩
  · rintro (⟨l,b⟩|⟨l,b⟩)
    · exact ⟨7,l,_,_,short_law.1,(miss_law _ _ _ _ _ fixed_law fixed_law _ _ _ _ short_law.1).mpr
        short_law.2.1,Nat.le_trans (Nat.le_of_eq short_law.2.2) b⟩
    · exact ⟨8,l,_,_,cheap_law.1,(miss_law _ _ _ _ _ fixed_law fixed_law _ _ _ _ cheap_law.1).mpr
        cheap_law.2.1,Nat.le_trans (Nat.le_of_eq cheap_law.2.2) b⟩

theorem cost_law : CostLaw := by
  intro c
  change (afford 7 c ↔ 114≤c) ∧ (afford 8 c ↔ 92≤c)
  have x : afford 7 c ↔ (7≤7 ∧ 114≤c) ∨ (8≤7 ∧ 92≤c) := exact_price_law 7 c
  have y : afford 8 c ↔ (7≤8 ∧ 114≤c) ∨ (8≤8 ∧ 92≤c) := exact_price_law 8 c
  rw [x,y];omega
end Calls
