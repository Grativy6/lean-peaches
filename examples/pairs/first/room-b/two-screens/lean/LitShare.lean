import WindowShare
import ExactReading
open Stripes.Left Stripes.Group3 Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option Elab.async false

namespace LitShare

def eqN (a b : Nat) := a = b
def ltN (a b : Nat) := a < b
def leN (a b : Nat) := a ≤ b
def eqB (a b : Bool) := a = b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def negP (a : Prop) := ¬a
def allN (f : Nat → Prop) := ∀ i, f i
def allMask (f : (Nat → Bool) → Prop) := ∀ s, f s
def someN (f : Nat → Prop) := ∃ i, f i
def timesN (a b : Nat) := a*b
def yesB := true
def chosen (m : Nat) (D : Nat → Bool) := (Icc 1 m).filter (fun i => D i=true)
def price (m : Nat) (D : Nat → Bool) := (chosen m D).card
def reads (m : Nat) (D : Nat → Bool) :=
  ∀ a ∈ Icc 1 (2^(m-1)), ∀ b ∈ Icc 1 (2^(m-1)),
    (∀ j ∈ chosen m D, atDigit m a j=atDigit m b j) → (openCase m a ↔ openCase m b)
def ask (m j : Nat) := decide (j ∈ request m)
def width := headLength
def steps := levels
def population (m : Nat) := 2^(m-1)
def accepted (m : Nat) := (answered m).card
def pending := openCase
def litAll := pass
def legal (m t : Nat) := 1≤t ∧ t≤2^(m-1)
def slots : Nat → Nat
  | 0 => 128
  | n+1 => slots n * 2^(n+10)
def bright : Nat → Nat
  | 0 => 127
  | n+1 => bright n * (2^(n+10)-1)

def Contains : Nat → (Nat → Bool) → Prop :=
fun m D => allN (fun i => implies (eqB (ask m i) yesB) (eqB (D i) yesB))

def EveryLaw : Prop :=
allN (fun m => allMask (fun D => implies (leN 28 m)
  (iffP (reads m D) (Contains m D))))

def PriceLaw : Prop :=
allN (fun m => allMask (fun D => implies (leN 28 m) (implies (reads m D)
  (leN (width m) (price m D)))))

def ExactLaw : Prop :=
allN (fun m => implies (leN 28 m)
  (both (reads m (ask m)) (eqN (price m (ask m)) (width m))))

def ShareLaw : Prop :=
allN (fun m => implies (leN 28 m)
  (ltN (timesN 507 (population m)) (timesN 512 (accepted m))))

def ProductLaw : Prop :=
allN (fun m => implies (leN 28 m)
  (eqN (timesN (accepted m) (slots (steps m))) (timesN (population m) (bright (steps m)))))

def MarginLaw : Prop :=
allN (fun m => implies (leN 28 m)
  (ltN (timesN (timesN 127 511) (population m)) (timesN (timesN 128 512) (accepted m))))

def CrossLaw : Prop :=
allN (fun m => implies (leN 28 m)
  (both (someN (fun t => both (legal m t) (both (pending m t) (litAll m t))))
    (someN (fun t => both (legal m t) (both (negP (pending m t)) (negP (litAll m t)))))))

private def count (m : Nat) (P : Nat → Prop) :=
  ((range (2^(m-1))).filter P).card

private theorem block (P : Nat → Prop) {D B M : Nat} (hd : 0<D) (le : B≤D)
    (fixed : ∀ t, P t ↔ P (D*(t/D))) :
    ((range (M*D)).filter (fun x => P x ∧ x%D < B)).card =
      ((range M).filter (fun i => P (D*i))).card * B := by
  have hB : B = (range B).card := (card_range B).symm
  conv_rhs => rw [hB,← card_product]
  apply card_bij (fun x _ => (x/D,x%D))
  · intro x hx
    simp only [mem_filter,mem_range,mem_product] at *
    exact ⟨⟨(Nat.div_lt_iff_lt_mul hd).mpr hx.1,(fixed x).mp hx.2.1⟩, hx.2.2⟩
  · intro x _ y _ eq
    simp only [Prod.mk.injEq] at eq
    exact (Nat.div_add_mod x D).symm.trans (by rw [eq.1,eq.2,Nat.div_add_mod])
  · rintro ⟨q,r⟩ h
    simp only [mem_product,mem_filter,mem_range] at h
    have lo : r<D := by omega
    have a : (r+D*q)/D=q := by rw [Nat.add_mul_div_left _ _ hd,Nat.div_eq_of_lt lo,zero_add]
    have b : (r+D*q)%D=r := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lo]
    refine ⟨r+D*q,?_,by rw [a,b]⟩
    rw [mem_filter,mem_range,b,fixed,a]
    exact ⟨(Nat.div_lt_iff_lt_mul hd).mp (a.trans_lt h.1.1),h.1.2,h.2⟩

private theorem thin {m s r : Nat} (hs : 1≤s) (room : s+r≤m) (P : Nat → Prop)
    (fixed : ∀ t, P t ↔ P (2^(m-s)*(t/2^(m-s)))) :
    count m (fun x => P x ∧ lit m x s r) * 2^r = count m P * (2^r-1) := by
  let D := 2^(m-s)
  let B := 2^(m-s-r)
  let M := 2^(s-1)
  let k := ((range M).filter (fun i => P (D*i))).card
  have pos : 0<D := Nat.two_pow_pos _
  have lo : B≤D := Nat.pow_le_pow_right (by decide) (by omega)
  have slots : 2^(m-1) = M*D := by
    unfold M D
    rw [←pow_add,show s-1+(m-s)=m-1 by omega]
  have size : D = B*2^r := by
    unfold D B
    rw [←pow_add,show m-s-r+r=m-s by omega]
  have all : count m P=k*D := by
    unfold count
    rw [slots]
    refine Eq.trans ?_ (block (M:=M) P pos le_rfl fixed)
    simp [Nat.mod_lt _ pos]
  have zerosCount : count m (fun t => P t ∧ zeros m t s r)=k*B := by
    unfold count
    rw [slots]
    refine Eq.trans ?_ (block (M:=M) P pos lo fixed)
    congr 1
    ext t
    simp only [mem_filter]
    exact Iff.rfl
  have total : count m (fun x => P x ∧ lit m x s r) + count m (fun t => P t ∧ zeros m t s r) =
      count m P := by
    unfold count
    rw [Nat.add_comm]
    convert card_filter_add_card_filter_not (s:=((range (2^(m-1))).filter P))
      (fun x => zeros m x s r) using 1
    simp only [filter_filter,lit_iff room]
    congr 2
    ext t
    simp only [mem_filter]
  rw [zerosCount,all,size] at total
  have rest : count m (fun x => P x ∧ lit m x s r) = k*B*(2^r-1) := by
    rw [Nat.mul_sub, mul_one]
    rw [← Nat.mul_assoc] at total
    omega
  rw [all,size,rest]
  ring

private def portion (m n t : Nat) : Prop :=
  lit m t 6 7 ∧ ∀ j<n, lit m t (stage (j+1)-1) (j+10)

private theorem spacing (i : Nat) : stage i + i + 10 ≤ stage (i+1) := by
  have big (x : Nat) (e : 7≤x) : 4*x+10≤2^x := by
    induction x,e using Nat.le_induction with
    | base => decide
    | succ n _ ih => rw [pow_succ];omega
  obtain ⟨lo,_,eq⟩ := stage_growth i
  have := big (stage i) (by omega)
  omega

private theorem match_prefix {s m j t : Nat} (le : j≤s) (hi : s≤m) :
    atDigit m t j=atDigit m (2^(m-s)*(t/2^(m-s))) j := by
  unfold atDigit
  rw [show m-j=(s-j)+(m-s) by omega,←Nat.testBit_div_two_pow,
    ← Nat.testBit_div_two_pow,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]

private theorem prefix_rule (m n : Nat) (late : 28≤m) (early : n<levels m) (t : Nat) :
    portion m n t ↔ portion m n (2^(m-(stage (n+1)-1))*(t/2^(m-(stage (n+1)-1)))) := by
  let S := stage (n+1)-1
  have mono : StrictMono stage := strictMono_nat_of_lt_succ (fun i => (stage_growth i).2.1)
  have hi : S≤m := by have := selected late early;unfold S;omega
  have same (a r : Nat) (le : a+r≤S) :
      lit m t a r ↔ lit m (2^(m-S)*(t/2^(m-S))) a r := by
    unfold lit
    apply exists_congr
    intro j
    apply and_congr_right
    intro low
    apply and_congr_right
    intro top
    rw [match_prefix (by omega : j≤S) hi]
  apply and_congr
  · have point : 112 ≤ stage (n+1) := first_stage.ge.trans (mono.monotone (by omega : 1≤n+1))
    exact same _ _ (by unfold S;omega)
  · apply forall_congr'
    intro j
    apply forall_congr'
    intro active
    have inc := mono.monotone (by omega : (j+1)+1≤n+1)
    have := spacing (j+1)
    exact same _ _ (by unfold S;omega)

private def hits (m n : Nat) := count m (portion m n)

private theorem start (m : Nat) (late : 28≤m) :
    hits m 0 * 128 = 2^(m-1)*127 := by
  have first := thin (s:=6) (r:=7) (m:=m) (by decide) (by omega) (fun _ => True) (by simp)
  have all : count m (fun _ => True) = 2^(m-1) := by simp [count]
  have eq : (fun t => True ∧ lit m t 6 7) = portion m 0 := by
    funext t
    simp [portion]
  rw [eq,all] at first
  exact first

private theorem advance (m n : Nat) (late : 28≤m) (early : n<levels m) :
    hits m (n+1) * 2^(n+10) = hits m n * (2^(n+10)-1) := by
  obtain ⟨lo,hi⟩ := selected late early
  have W := thin lo hi (portion m n) (prefix_rule m n late early)
  have eq : (fun x => portion m n x ∧ lit m x (stage (n+1)-1) (n+10)) = portion m (n+1) := by
    funext x
    simp only [portion,Nat.forall_lt_succ_right, and_assoc]
  rw [eq] at W
  exact W

private theorem exact_size (m n : Nat) (late : 28≤m) (early : n≤levels m) :
    hits m n * slots n = 2^(m-1) * bright n := by
  induction n with
  | zero => exact start m late
  | succ n ih =>
    have Q := advance m n late early
    rw [slots,bright]
    calc
      _ = hits m (n+1) * 2^(n+10) * slots n := by ring
      _ = hits m n * slots n * (2^(n+10)-1) := by rw [Q]; ring
      _ = _ := by rw [ih (by omega)]; ring

private theorem margin (m n : Nat) (late : 28≤m) (early : n≤levels m) :
    2^(m-1)*127*(511*2^n+1) ≤ hits m n * 128 * (512*2^n) := by
  induction n with
  | zero => rw [start m late]; norm_num
  | succ n ih =>
    let r := 2^n
    have pos : 0<r := Nat.two_pow_pos _
    have exp : 2^(n+10) = 1024*r := by unfold r;rw [pow_add,mul_comm];rfl
    have move := advance m n late early
    rw [exp] at move
    have algebra : (511*(r*2)+1)*(512*r) ≤ (511*r+1)*(1024*r-1) := by
      apply Nat.le_of_add_le_add_right (b:=511*r+1)
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      nlinarith
    have last := Nat.mul_le_mul_right (1024*r-1) (ih (by omega))
    rw [pow_succ]
    change 2^(m-1)*127*(511*(r*2)+1) ≤ hits m (n+1)*128*(512*(r*2))
    apply Nat.le_of_mul_le_mul_right _ (show 0<512*r by omega)
    calc
      _ = 2^(m-1)*127*((511*(r*2)+1)*(512*r)) := by ring
      _ ≤ 2^(m-1)*127*((511*r+1)*(1024*r-1)) := Nat.mul_le_mul_left _ algebra
      _ = 2^(m-1)*127*(511*r+1)*(1024*r-1) := by ring
      _ ≤ hits m n * 128 * (512*r)*(1024*r-1) := last
      _ = (hits m n * (1024*r-1)) * 128 * (512*r) := by ring
      _ = _ := by rw [←move];ring

private theorem improved (m : Nat) (late : 28≤m) :
    64897 * 2^(m-1) < 65536 * (answered m).card := by
  let n := levels m
  have M := margin m n late le_rfl
  change 64897 * 2^(m-1) < 65536 * hits m n
  apply Nat.lt_of_mul_lt_mul_right (a:=2^n)
  have pos : 0 < 2^(m-1) := Nat.two_pow_pos _
  calc
    _ < 2^(m-1)*127*(511*2^n+1) := by nlinarith
    _ ≤ _ := M
    _ = _ := by ring

private def second (m : Nat) :=
  2^(m-5) ||| ((2^(m-13)-1) ^^^ (2:Nat)^0)

private theorem second_read {m i : Nat} (late : 28≤m) (low : 1 ≤ i) (fit : i < m) :
    atDigit m (second m) i=true ↔ i=5 ∨ 13 < i := by
  unfold second atDigit
  rw [Nat.testBit_or,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
    Nat.testBit_two_pow,Nat.testBit_two_pow]
  simp [show (m-5=m-i) ↔ i=5 by omega,show 0 ≠ m-i by omega,
    show (m-i < m-13) ↔ 13 < i by omega]

private theorem first_example {m : Nat} (late : 28≤m) :
    1≤filled m 264 ∧ filled m 264 ≤ 2^(m-1) ∧ openCase m (filled m 264) ∧ pass m (filled m 264) := by
  have odd : (filled m 264).testBit 0=true := by rw [filled_digit,ite_eq_left (by omega)]
  refine ⟨mark_low odd,(filled_size late (by decide : 264 < 512)).le,
    (filled_test late (fun _ _ => rfl)).mpr ⟨odd,by unfold fitsHead; decide⟩,?_,?_⟩
  · refine ⟨7,by decide,by decide,?_⟩
    rw [atDigit,filled_digit,ite_eq_right (by omega), show m-7-(m-10)=3 by omega]
    decide
  · intro j h
    have bound := (selected late h).2
    have inc : 112≤stage (j+1) :=
      first_stage.ge.trans ((strictMono_nat_of_lt_succ
        (fun i => (stage_growth i).2.1)).monotone (by omega : 1≤j+1))
    refine ⟨stage (j+1),by omega,by omega,?_⟩
    rw [atDigit,filled_digit,ite_eq_left (by omega)]

private theorem second_example {m : Nat} (late : 28≤m) :
    1≤second m ∧ second m≤2^(m-1) ∧ ¬openCase m (second m) ∧ ¬pass m (second m) := by
  have five := (second_read late (by decide : 1≤5) (by omega)).mpr (.inl rfl)
  have low : (second m).testBit 0=false := by
    unfold second
    rw [Nat.testBit_or,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
      Nat.testBit_two_pow,Nat.testBit_two_pow]
    simp [show m-5≠0 by omega,show 0<m-13 by omega]
  have small : second m < 2^(m-1) := by
    have sub := Nat.pow_le_pow_right (by decide : 0<2) (by omega : m-13≤m-1)
    have pos := Nat.two_pow_pos (m-13)
    apply Nat.or_lt_two_pow
    · exact Nat.pow_lt_pow_right (by decide) (by omega)
    · exact Nat.xor_lt_two_pow (by omega) (Nat.pow_lt_pow_right (by decide) (by omega))
  refine ⟨mark_low five,small.le,?_,?_⟩
  · rw [read_blank late]
    rintro (hit|⟨s,a,b,H⟩)
    · exact no_front low hit
    obtain ⟨enough,le,short⟩ := last_range late a b
    by_cases eq : s=4
    · subst s
      exact Bool.noConfusion (five.symm.trans (H 5 (by decide) (by decide)))
    have beyond : 13<lastPos s := by rw [lastPos,ite_eq_right eq];omega
    exact Bool.noConfusion (((second_read late (by omega : 1≤lastPos s)
      (by omega)).mpr (.inr beyond)).symm.trans (H _ enough le_rfl))
  · rintro ⟨⟨j,a,b,B⟩,_⟩
    have := (second_read late (by omega : 1≤j) (by omega)).mp B
    omega

private theorem asked {m : Nat} (late : 28≤m) : chosen m (ask m) = request m := by
  have z := head_room late
  ext i
  simp only [chosen,mem_filter,ask,decide_eq_true_eq,and_iff_right_iff_imp]
  intro E
  rw [mem_Icc]
  rcases (show i=m ∨ 2 ≤ i ∧ i≤headLength m by simpa [request] using E) with rfl|H
  · exact ⟨by omega,le_rfl⟩
  · omega

theorem every_law : EveryLaw := by
  intro m D h
  change 28≤m at h
  constructor
  · intro H i key
    have mem : i ∈ request m := of_decide_eq_true key
    exact (mem_filter.mp (Stripes.Left.necessary_set h (chosen m D) (filter_subset _ _) H mem)).2
  · intro K a A b B E
    apply Stripes.Left.determines h (mem_Icc.mp A).2 (mem_Icc.mp B).2
    intro i J
    have inside := (mem_filter.mp (show i∈chosen m (ask m) by rw [asked h];exact J)).1
    exact E i (mem_filter.mpr ⟨inside,K i (decide_eq_true J)⟩)

theorem price_law : PriceLaw := by
  intro m D h H
  exact Stripes.Left.minimum_read h (chosen m D) (filter_subset _ _) H

theorem exact_law : ExactLaw := by
  intro m h
  refine ⟨(every_law m (ask m) h).mpr (fun _ w=>w),?_⟩
  change (chosen m (ask m)).card=headLength m
  rw [asked h]
  exact Stripes.Left.ask_count h

theorem share_law : ShareLaw := by
  intro m h
  exact Stripes.Group3.share h

theorem product_law : ProductLaw := by
  intro m h
  exact exact_size m (levels m) h le_rfl

theorem margin_law : MarginLaw := by
  intro m h
  exact improved m h

theorem cross_law : CrossLaw := by
  intro m h
  obtain ⟨a,b,c,d⟩ := first_example h
  obtain ⟨e,f,g,i⟩ := second_example h
  exact ⟨⟨_,⟨a,b⟩,c,d⟩,⟨_,⟨e,f⟩,g,i⟩⟩

end LitShare
