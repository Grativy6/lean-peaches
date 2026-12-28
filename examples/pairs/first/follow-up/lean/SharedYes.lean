import MustAsk

/-! The price of giving the two Yes regions one and the same private
path. Only the final level is read. Each test leaves it unchanged. -/
noncomputable section
namespace SharedYes
open ExamplePrice ProbeTree Set
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

inductive Site where
  | A | B | C | D | E
open Site
abbrev Tree := ProbeTree.Tree
abbrev Samples := Site → Set ℝ
abbrev Money := Site → ℝ
def noise4 : ℝ := 4*ExamplePrice.noise
def cut (i j : ℝ) := noise4/(j-i)^2
def price (i j k l : ℝ) := cut i j + cut k l
def close (x y : ℝ) := |y-x| ≤ 0.00005
def narrow (i j k l : ℝ) := i < j ∧ j ≤ k ∧ k < l ∧ j-i ≤ 0.000379122 ∧ l-k ≤ 0.003681
def box : Site → ℝ → Prop
  | A,x => x ≤ 0.330
  | B,x => 0.4174002 ≤ x ∧ x ≤ 0.4174343
  | C,x => 0.4178132 ≤ x ∧ x ≤ 0.4178473
  | D,x => 1.0236656 ≤ x ∧ x ≤ 1.0236843
  | E,x => 1.02736403 ≤ x
def boxed (s : Samples) := (∀ a, (s a).Nonempty) ∧ ∀ a x, x∈s a → box a x
def anchored (s : Samples) :=
  ∃ i ∈ s B, ∃ j ∈ s C, ∃ k ∈ s D, ∃ l ∈ s E, narrow i j k l
def edges (s : Samples) (b c d e : ℝ) :=
  IsLUB (s B) b ∧ IsGLB (s C) c ∧ IsLUB (s D) d ∧ IsGLB (s E) e
def hasEdges (s : Samples) := ∃ b c d e, edges s b c d e
def normal (money : Money) :=
  0.62534 < money C ∧ money C < 0.62535 ∧ ∀ a, money C ≤ money a
def answer : Site → Bool
  | C | D => true
  | _ => false
def funded (s : Samples) (money : Money) (extra : ℝ) (t : Tree Bool) :=
  ∀ a x, x ∈ s a → ok t x ∧ eval t x = answer a ∧ fees t x ≤ money a + extra
def can (s : Samples) (money : Money) (extra : ℝ) :=
  ∃ t, funded s money extra t ∧ ∃ x∈s C, ∃ y∈s D, trail t x = trail t y
def together (s : Samples) (money : Money) (extra : ℝ) :=
  ∃ t, funded s money extra t ∧ ∀ x∈s C, ∀ y∈s D, trail t x = trail t y
def available (s : Samples) (money : Money) := ∃ t, funded s money 0 t
def allSamples (p : Samples → Prop) := ∀ s, boxed s → p s
def allMoney (p : Money → Prop) := ∀ m, normal m → p m
def atEdges (s : Samples) (p : ℝ → ℝ → ℝ → ℝ → Prop) := ∀ b c d e, edges s b c d e → p b c d e
def allR (p : ℝ → Prop) := ∀ x, p x
def allReaders (p : (α : Type) → Tree α → Prop) := ∀ α t, p α t
def allFour (p : ℝ → ℝ → ℝ → ℝ → Prop) := ∀ i j k l, p i j k l
def separates {α : Type} (t : Tree α) (i j k l : ℝ) :=
  ok t i ∧ ok t j ∧ ok t k ∧ ok t l ∧ eval t i ≠ eval t j ∧ eval t k ≠ eval t l
def shared {α : Type} (t : Tree α) (x y : ℝ) := trail t x = trail t y
def ordered (i j k l : ℝ) := i<j ∧ j≤k ∧ k<l
def cheap {α : Type} (t : Tree α) (x : ℝ) := fees t x < 0.62535
def covers (m : Money) (a z : ℝ) := z ≤ m C + a
def gives {α : Type} (t : Tree α) (x z : ℝ) := z ≤ fees t x
def safeAt {α : Type} (t : Tree α) (x : ℝ) := ok t x
def given (p q : Prop) := p → q
def both (p q : Prop) := p ∧ q
def deny (p : Prop) := ¬p
def iffP (p q : Prop) := p ↔ q
def below : ℝ := 0.00508355
def above : ℝ := 0.00583
def barrier : ℝ := 0.63043355
def calibrated := ∃ s m, boxed s ∧ anchored s ∧ normal m
def fixedTree (p q : Test) : Tree Bool :=
  .ask p (.ask q (.leaf false) (.leaf false)) (.ask q (.leaf true) (.leaf false))
def report : Site → List Bool
  | A | B => [false,false]
  | C | D => [true,false]
  | E => [true,true]
def flat (s : Samples) (m : Money) (a : ℝ) :=
  ∃ p q, funded s m a (fixedTree p q) ∧
    ∀ i x, x ∈ s i → trail (fixedTree p q) x = report i ∧ fees (fixedTree p q) x = p.fee + q.fee

def FourLaw : Prop :=
  allReaders (fun _U t => allFour (fun i j k l => given (ordered i j k l)
    (given (separates t i j k l) (given (shared t j k)
      (gives t j (price i j k l))))))

def CloseLaw : Prop :=
  allReaders (fun _U t => allFour (fun i j k l => given (narrow i j k l)
    (given (separates t i j k l) (allR (fun x => allR (fun y =>
      given (both (safeAt t x) (safeAt t y))
        (given (both (close x j) (close y k)) (given (shared t x y)
          (gives t x barrier)))))))))

def ExtraLaw : Prop :=
  allReaders (fun _U t => allFour (fun i j k l => given (narrow i j k l)
    (given (separates t i j k l) (allR (fun x => allR (fun y =>
      given (both (safeAt t x) (safeAt t y))
        (given (both (close x j) (close y k)) (given (cheap t x)
          (deny (shared t x y))))))))))

def EdgeLaw : Prop :=
  allSamples (fun s => hasEdges s)

def ThresholdLaw : Prop :=
  allSamples (fun s => allMoney (fun m => atEdges s (fun b c d e =>
    allR (fun a => iffP (can s m a) (covers m a (price b c d e))))))

def JointLaw : Prop :=
  allSamples (fun s => allMoney (fun m => allR (fun a =>
    iffP (can s m a) (together s m a))))

def LimitLaw : Prop :=
  allSamples (fun s => allMoney (fun m => given (anchored s) (deny (can s m below))))

def GrantLaw : Prop :=
  allSamples (fun s => allMoney (fun m => together s m above))

def SeparateLaw : Prop :=
  allSamples (fun s => allMoney (fun m => available s m))

def WitnessLaw : Prop :=
  calibrated

def FlatLaw : Prop :=
  allSamples (fun s => allMoney (fun m => allR (fun a =>
    iffP (can s m a) (flat s m a))))

theorem noise_pos : 0 < noise4 := by
  norm_num [noise4,noise,kB]

theorem edge_price {p : Test} {i j : ℝ} (h : Meter.Meets noise p.fee i j p.mark) :
    cut i j ≤ p.fee := by
  have lt := h.1.trans h.2.1
  apply (div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr lt))).mpr
  exact (Meter.midpoint lt p.nonneg).mp ⟨_,h⟩

theorem four_law : FourLaw := by
  rintro U t i j k l ⟨a,b,c⟩ ⟨hi,hj,hk,hl,d,f⟩ s
  obtain ⟨p,_,p1,hp⟩ := MustAsk.witness t a hi hj d
  obtain ⟨r,p2,_,hr⟩ := MustAsk.witness t c hk hl f
  rw [← MustAsk.same t s] at p2
  have ne : p ≠ r := by
    intro h
    subst r
    exact (hp.2.1.trans_le b).not_ge hr.1.le
  have H := FixedList.pair_price p1 p2 ne
  rw [MustAsk.bill] at H
  exact (add_le_add (edge_price hp) (edge_price hr)).trans H

theorem short {U : Type} {t : Tree U} {x y : ℝ} (ox : ok t x) (oy : ok t y)
    (low : fees t x ≤ 1) (near : close x y) : trail t x = trail t y := by
  by_contra diff
  have e := ProbeTree.first_split t ox oy diff
  have z := pow_le_pow_left₀ (abs_nonneg _) (show |y-x| ≤ 0.00005 from near) 2
  rw [sq_abs] at z
  exact (by norm_num : ¬(0.00000008966:ℝ) < 1 * 0.00005^2)
    (Leaky.currency.2.2.1.trans_le (e.trans (mul_le_mul low z (sq_nonneg _) zero_le_one)))

theorem lower {i j k l : ℝ} (n : narrow i j k l) : barrier ≤ price i j k l := by
  obtain ⟨a,_,c,u,v⟩ := n
  have L : (0.62381622:ℝ) ≤ cut i j := by
    apply (le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr a))).mpr
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr a.le) u 2)
      (by norm_num : (0:ℝ)≤0.62381622)).trans
    norm_num [noise4,noise,kB]
  have R : (0.00661733:ℝ) ≤ cut k l := by
    apply (le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr c))).mpr
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr c.le) v 2)
      (by norm_num : (0:ℝ)≤0.00661733)).trans
    norm_num [noise4,noise,kB]
  unfold barrier price
  linarith only [L,R]

theorem close_law : CloseLaw := by
  rintro U t i j k l n sep x y ⟨ox,oy⟩ ⟨nx,ny⟩ tie
  change barrier ≤ fees t x
  by_cases z : fees t x ≤ 1
  · have tx := short ox sep.2.1 z nx
    have ty := short oy sep.2.2.1 ((same_trail t tie).2.symm.trans_le z) ny
    have e : trail t j = trail t k := tx.symm.trans ((show trail t x = trail t y from tie).trans ty)
    have h : ordered i j k l := ⟨n.1,n.2.1,n.2.2.1⟩
    exact (lower n).trans ((show price i j k l ≤ fees t j from
      four_law U t i j k l h sep e).trans_eq (same_trail t tx).2.symm)
  · unfold barrier;linarith

theorem extra_law : ExtraLaw := by
  intro U t i j k l h sep x y okXY near small togetherXY
  have z : barrier ≤ fees t x := close_law U t i j k l h sep x y okXY near togetherXY
  unfold cheap at small
  unfold barrier at z
  linarith

theorem edge_law : EdgeLaw := by
  intro s boxedS
  refine ⟨sSup (s B),sInf (s C),sSup (s D),sInf (s E),
    isLUB_csSup (boxedS.1 B) ⟨0.4174343,?_⟩,isGLB_csInf (boxedS.1 C) ⟨0.4178132,?_⟩,
    isLUB_csSup (boxedS.1 D) ⟨1.0236843,?_⟩,isGLB_csInf (boxedS.1 E) ⟨1.02736403,?_⟩⟩
  · exact fun _ h => (boxedS.2 B _ h).2
  · exact fun _ h => (boxedS.2 C _ h).1
  · exact fun _ h => (boxedS.2 D _ h).2
  · exact fun _ h => boxedS.2 E _ h

variable {s : Samples} {b c d e : ℝ}

theorem bounds (h : boxed s) (p : edges s b c d e) :
    (0.4174002 ≤ b ∧ b ≤ 0.4174343) ∧ (0.4178132 ≤ c ∧ c ≤ 0.4178473) ∧
    (1.0236656 ≤ d ∧ d ≤ 1.0236843) ∧ 1.02736403 ≤ e := by
  obtain ⟨u,v,w,z⟩ := p
  obtain ⟨i,I⟩ := h.1 B
  obtain ⟨j,J⟩ := h.1 C
  obtain ⟨k,K⟩ := h.1 D
  exact ⟨⟨(h.2 B i I).1.trans (u.1 I),u.2 (fun _ t => (h.2 B _ t).2)⟩,
    ⟨v.2 (fun _ t => (h.2 C _ t).1),(v.1 J).trans (h.2 C j J).2⟩,
    ⟨(h.2 D k K).1.trans (w.1 K),w.2 (fun _ t => (h.2 D _ t).2)⟩,
    z.2 (fun _ t => h.2 E _ t)⟩

theorem top_price (h : boxed s) (p : edges s b c d e) :
    price b c d e ≤ 0.63117 := by
  obtain ⟨⟨_,u⟩,⟨v,_⟩,⟨_,w⟩,z⟩ := bounds h p
  have L : cut b c ≤ (0.624548:ℝ) := by
    apply (div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < c-b))).mpr
    have g : (0.0003789:ℝ) ≤ c-b := by linarith
    apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) g 2)
      (by norm_num : (0:ℝ) ≤ 0.624548))
    norm_num [noise4,noise,kB]
  have R : cut d e ≤ (0.006622:ℝ) := by
    apply (div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < e-d))).mpr
    have g : (0.00367973:ℝ) ≤ e-d := by linarith
    apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) g 2)
      (by norm_num : (0:ℝ) ≤ 0.006622))
    norm_num [noise4,noise,kB]
  unfold price
  linarith only [L,R]

/-- Transport a bound from all pairs to the two limits without declaring
that either limit is attainable. -/
theorem limit_cut {L R : Set ℝ} {u v z : ℝ} (left : IsLUB L u) (right : IsGLB R v)
    (L0 : L.Nonempty) (R0 : R.Nonempty) (lt : u < v)
    (cost : ∀ i ∈ L, ∀ j ∈ R, cut i j ≤ z) : cut u v ≤ z := by
  obtain ⟨x,hx⟩ := L0
  obtain ⟨y,hy⟩ := R0
  have order {i j} (hi : i∈L) (hj : j∈R) : 0 < j-i :=
    sub_pos.mpr (((left.1 hi).trans_lt lt).trans_le (right.1 hj))
  have pz : 0 < z := (div_pos noise_pos (sq_pos_of_pos (order hx hy))).trans_le (cost x hx y hy)
  let r := Real.sqrt (noise4/z)
  have enough (i) (hi : i∈L) (j) (hj : j∈R) : r ≤ j-i := by
    have k := (div_le_iff₀ (sq_pos_of_pos (order hi hj))).mp (cost i hi j hj)
    exact Real.sqrt_le_iff.mpr ⟨(order hi hj).le,(div_le_iff₀ pz).mpr (k.trans_eq (mul_comm _ _))⟩
  have sharp : r ≤ v-u := by
    apply le_sub_comm.mpr
    apply left.2
    intro i hi
    apply le_sub_iff_add_le.mpr
    apply right.2
    intro j hj
    linarith [enough i hi j hj]
  have K := (div_le_iff₀ pz).mp (Real.sqrt_le_iff.mp sharp).2
  exact (div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr lt))).mpr (K.trans_eq (mul_comm _ _))

theorem required {m : Money} {a : ℝ} (h : boxed s) (p : edges s b c d e)
    (r : can s m a) : price b c d e ≤ m C + a := by
  by_cases enough : 1 ≤ m C + a
  · exact (top_price h p).trans (by linarith)
  obtain ⟨t,P,x,X,y,Y,tie⟩ := r
  have priceX := (P C x X).2.2
  have tx (j : ℝ) (J : j ∈ s C) : trail t x = trail t j := by
    apply short (P C x X).1 (P C j J).1 (by linarith)
    have xBox := h.2 C x X
    have jBox := h.2 C j J
    rw [box] at xBox jBox
    apply abs_le.mpr
    constructor <;> linarith
  have ty (k : ℝ) (K : k ∈ s D) : trail t y = trail t k := by
    apply short (P D y Y).1 (P D k K).1 (by linarith [(same_trail t tie).2])
    have yBox := h.2 D y Y
    have kBox := h.2 D k K
    rw [box] at yBox kBox
    apply abs_le.mpr
    constructor <;> linarith
  obtain ⟨b0,c0,d0,e0⟩ := bounds h p
  obtain ⟨ub,lc,ud,le⟩ := p
  unfold price
  apply le_sub_iff_add_le.mp
  apply limit_cut ub lc (h.1 B) (h.1 C) (by linarith)
  intro i I j J
  apply le_sub_comm.mp
  apply limit_cut ud le (h.1 D) (h.1 E) (by linarith)
  intro k K l L
  have tie' := (tx j J).symm.trans (tie.trans (ty k K))
  have ord : ordered i j k l := by
    have cj := (show 0.4178132 ≤ j ∧ j ≤ 0.4178473 from h.2 C j J)
    have dk := (show 1.0236656 ≤ k ∧ k ≤ 1.0236843 from h.2 D k K)
    exact ⟨(ub.1 I).trans_lt ((by linarith : b<c).trans_le (lc.1 J)),
      by linarith, (ud.1 K).trans_lt ((by linarith : d<e).trans_le (le.1 L))⟩
  have splits : separates t i j k l := by
    refine ⟨(P B i I).1,(P C j J).1,(P D k K).1,(P E l L).1,?_,?_⟩
    · rw [(P B i I).2.1,(P C j J).2.1]; decide
    · rw [(P D k K).2.1,(P E l L).2.1]; decide
  have total : price i j k l ≤ fees t j := four_law Bool t i j k l ord splits tie'
  unfold price at total
  linarith [(P C j J).2.2]

def gate (u v : ℝ) : Test :=
  ⟨(u+v)/2, cut u v, div_nonneg noise_pos.le (sq_nonneg _)⟩

theorem halfway {u v : ℝ} (p : u<v) :
    noise ≤ (gate u v).fee * ((v-u)/2)^2 := by
  have z := sub_pos.mpr p
  change noise ≤ 4*noise/(v-u)^2 * ((v-u)/2)^2
  exact le_of_eq (by field_simp; ring)

theorem left {u v x : ℝ} (p : u<v) (l : x≤u) :
    bit (gate u v) x = false ∧ clear (gate u v) x := by
  apply Branching.left_test l (by unfold gate; dsimp;linarith)
  convert halfway p using 2
  change ((u+v)/2 - u)^2 = ((v-u)/2)^2
  ring

theorem right {u v x : ℝ} (p : u<v) (l : v≤x) :
    bit (gate u v) x = true ∧ clear (gate u v) x := by
  apply Branching.right_test l (by unfold gate;dsimp;linarith)
  convert halfway p using 2
  change (v-(u+v)/2)^2 = ((v-u)/2)^2
  ring

def common (b c d e : ℝ) : Tree Bool :=
  .ask (gate b c) (.leaf false) (.ask (gate d e) (.leaf true) (.leaf false))

theorem enough_money {m : Money} {a : ℝ} (h : boxed s) (n : normal m) (p : edges s b c d e)
    (bill : price b c d e ≤ m C + a) : together s m a := by
  obtain ⟨b0,c0,d0,e0⟩ := bounds h p
  obtain ⟨ub,lc,ud,le⟩ := p
  have fine : b < c := by linarith
  have last : d < e := by linarith
  have low (x : ℝ) (l : x≤b) :
      ok (common b c d e) x ∧ eval (common b c d e) x = false ∧
      fees (common b c d e) x ≤ price b c d e := by
    obtain ⟨bit1,clear1⟩ := left fine l
    have pos : 0 ≤ cut d e := (gate d e).nonneg
    simp [common,ok,eval,fees,ProbeTree.next,bit1,clear1,price]
    exact le_add_of_nonneg_right pos
  have mid (x : ℝ) (l : c≤x) (u : x≤d) :
      (ok (common b c d e) x ∧ eval (common b c d e) x = true ∧
       fees (common b c d e) x ≤ price b c d e) ∧
       trail (common b c d e) x = [true,false] := by
    obtain ⟨bit1,clear1⟩ := right fine l
    obtain ⟨bit2,clear2⟩ := left last u
    simp [common,ok,eval,fees,trail,ProbeTree.next,bit1,bit2,clear1,clear2]
    exact le_rfl
  have high (x : ℝ) (l : e≤x) :
      ok (common b c d e) x ∧ eval (common b c d e) x = false ∧
      fees (common b c d e) x ≤ price b c d e := by
    obtain ⟨bit1,clear1⟩ := right fine (by linarith : c≤x)
    obtain ⟨bit2,clear2⟩ := right last l
    simp [common,ok,eval,fees,ProbeTree.next,bit1,bit2,clear1,clear2]
    exact le_rfl
  have Cend {x} (z : x ∈ s C) : x≤d := by
    have w := (h.2 C x z).2;linarith
  have Dstart {y} (z : y ∈ s D) : c≤y := by
    have w := (h.2 D y z).1;linarith
  refine ⟨common b c d e,?_,?_⟩
  · intro i x t
    have P : ok (common b c d e) x ∧ eval (common b c d e) x = answer i ∧
        fees (common b c d e) x ≤ price b c d e := by
      cases i with
      | A => exact low x ((show x≤0.330 from h.2 A x t).trans (by linarith))
      | B => exact low x (ub.1 t)
      | C => exact (mid x (lc.1 t) (Cend t)).1
      | D => exact (mid x (Dstart t) (ud.1 t)).1
      | E => exact high x (le.1 t)
    exact ⟨P.1,P.2.1,P.2.2.trans (bill.trans (add_le_add_left (n.2.2 i) a))⟩
  · intro x u y v
    exact (mid x (lc.1 u) (Cend u)).2.trans (mid y (Dstart v) (ud.1 v)).2.symm

theorem some_shared {m : Money} {a : ℝ} (h : boxed s) (t : together s m a) : can s m a := by
  obtain ⟨x,X⟩ := h.1 C
  obtain ⟨y,Y⟩ := h.1 D
  obtain ⟨reader,P,K⟩ := t
  exact ⟨reader,P,x,X,y,Y,K x X y Y⟩

theorem threshold_law : ThresholdLaw := by
  intro s h m n b c d e p a
  exact ⟨required h p,fun z => some_shared h (enough_money h n p z)⟩

theorem joint_law : JointLaw := by
  intro s h m n a
  obtain ⟨b,c,d,e,p⟩ := edge_law s h
  exact ⟨fun z => enough_money h n p (required h p z),some_shared h⟩

theorem limit_law : LimitLaw := by
  rintro s h m n ⟨i,I,j,J,k,K,l,L,small⟩ sharedPath
  obtain ⟨t,P,path⟩ := (joint_law s h m n below).mp sharedPath
  have sep : separates t i j k l := by
    refine ⟨(P B i I).1,(P C j J).1,(P D k K).1,(P E l L).1,?_,?_⟩
    · rw [(P B i I).2.1,(P C j J).2.1]; decide
    · rw [(P D k K).2.1,(P E l L).2.1]; decide
  have ord : ordered i j k l := ⟨small.1,small.2.1,small.2.2.1⟩
  have z : price i j k l ≤ fees t j := four_law Bool t i j k l ord sep (path j J k K)
  have cap := (lower small).trans (z.trans (P C j J).2.2)
  unfold barrier below at cap
  linarith only [cap,n.2.1]

theorem grant_law : GrantLaw := by
  intro s h m n
  obtain ⟨b,c,d,e,p⟩ := edge_law s h
  apply enough_money h n p
  unfold above
  linarith only [top_price h p,n.1]

def splitPlan : Tree Bool :=
  .ask (gate 0.4178473 1.0236656)
    (.ask (gate 0.4174343 0.4178132) (.leaf false) (.leaf true))
    (.ask (gate 1.0236843 1.02736403) (.leaf true) (.leaf false))

theorem split_correct (a : Site) (x : ℝ) (hx : box a x) :
    ok splitPlan x ∧ eval splitPlan x = answer a ∧ fees splitPlan x ≤ 0.62534 := by
  have lt : (0.4174343:ℝ)<0.4178132 := by norm_num
  have rt : (1.0236843:ℝ)<1.02736403 := by norm_num
  have mid : (0.4178473:ℝ)<1.0236656 := by norm_num
  have no (q : x≤0.4174343) : ok splitPlan x ∧ eval splitPlan x=false ∧ fees splitPlan x ≤ 0.62534 := by
    obtain ⟨b1,h1⟩ := left mid (by linarith : x≤0.4178473)
    obtain ⟨b2,h2⟩ := left lt q
    simp [splitPlan,ok,eval,fees,ProbeTree.next,b1,h1,b2,h2]
    norm_num [gate,cut,noise4,noise,kB]
  cases a <;> rw [box] at hx
  · exact no (by linarith)
  · exact no hx.2
  · obtain ⟨b1,h1⟩ := left mid hx.2
    obtain ⟨b2,h2⟩ := right lt hx.1
    simp [answer,splitPlan,ok,eval,fees,ProbeTree.next,b1,h1,b2,h2]
    norm_num [gate,cut,noise4,noise,kB]
  · obtain ⟨b1,h1⟩ := right mid hx.1
    obtain ⟨b2,h2⟩ := left rt hx.2
    simp [answer,splitPlan,ok,eval,fees,ProbeTree.next,b1,h1,b2,h2]
    norm_num [gate,cut,noise4,noise,kB]
  · obtain ⟨b1,h1⟩ := right mid (by linarith : 1.0236656 ≤ x)
    obtain ⟨b2,h2⟩ := right rt hx
    simp [answer,splitPlan,ok,eval,fees,ProbeTree.next,b1,h1,b2,h2]
    norm_num [gate,cut,noise4,noise,kB]

theorem separate_law : SeparateLaw := by
  intro s h m n
  refine ⟨splitPlan,fun a x X => ?_⟩
  obtain ⟨u,v,z⟩ := split_correct a x (h.2 a x X)
  exact ⟨u,v,z.trans (by linarith only [n.1,n.2.2 a])⟩

/- Grounding. These sets contain exactly the outputs of the original
eight histories under their allowed real perturbations. -/
def site (m : Skip.Mask) (j : Bool) : Site :=
  match m.no15,m.no16,j with
  | true,false,_ => A
  | false,false,true => B
  | false,false,false => C
  | false,true,_ => D
  | true,true,_ => E

def actual : Samples := fun a => {x | ∃ m j, site m j = a ∧ Five.run m j x}
def money : Money
  | A => Payout.budget Skip.only15
  | B | C => Payout.budget Skip.normal
  | D => Payout.budget Skip.only16
  | E => Payout.budget Skip.both

theorem actual_boxed : boxed actual := by
  constructor
  · intro a
    cases a with
    | A => exact ⟨_,Skip.only15,true,rfl,Five.quiet_ok _ _⟩
    | B => exact ⟨_,Skip.normal,true,rfl,Five.quiet_ok _ _⟩
    | C => exact ⟨_,Skip.normal,false,rfl,Five.quiet_ok _ _⟩
    | D => exact ⟨_,Skip.only16,true,rfl,Five.quiet_ok _ _⟩
    | E => exact ⟨_,Skip.both,true,rfl,Five.quiet_ok _ _⟩
  rintro _ x ⟨m,j,rfl,t,z,ht,hz,rfl⟩
  obtain ⟨lo,hi⟩ := (Tracks.path m j ht hz).2
  rcases m with ⟨a,b⟩
  cases a <;> cases b <;> cases j <;>
    norm_num [Tracks.band,Tubes.S,site,box] at hi lo ⊢ <;>
    first | linarith only [lo,hi] | constructor <;> linarith only [lo,hi]

theorem actual_anchored : anchored actual := by
  obtain ⟨i,j,I,J,u,U,X⟩ := FixedList.left_pair
  obtain ⟨k,l,K,L,V,v,Y⟩ := FixedList.right_pair
  exact ⟨i,⟨Skip.normal,true,rfl,I⟩,j,⟨Skip.normal,false,rfl,J⟩,k,
    ⟨Skip.only16,true,rfl,K⟩,l,⟨Skip.both,true,rfl,L⟩,u,by linarith,v,X,Y⟩

theorem bottom (m : Skip.Mask) : Payout.budget Skip.normal ≤ Payout.budget m := by
  apply Payout.credits_le
  intro i hi
  have ne : i ≠ 16 := by omega
  simp only [Skip.moves,Skip.off,Skip.mode,Skip.normal,decide_eq_false ne,
    Bool.false_and,Bool.and_false,Bool.or_self, Bool.not_false,Bool.true_and,
    Bool.false_eq_true,ite_false]
  split_ifs <;> norm_num
  simp_all

theorem actual_money : normal money := by
  exact ⟨Five.bank_floor _,Five.bank_cap,fun i => by cases i <;> exact bottom _⟩

theorem witness_law : WitnessLaw := by
  exact ⟨actual,money,actual_boxed,actual_anchored,actual_money⟩

theorem original {U : Type} {q : Skip.Mask → Bool → U} {t : Tree U}
    (cert : Five.certified q t)
    (a : q Skip.normal true ≠ q Skip.normal false)
    (b : q Skip.only16 true ≠ q Skip.both true) {x y : ℝ}
    (leftRun : Five.run Skip.normal false x) (rightRun : Five.run Skip.only16 true y) :
    trail t x ≠ trail t y :=
  MustAsk.extra_bit cert a b leftRun rightRun

/-- Supply the six inputs of the stronger universal comparison.
The two allowed runs x and y need not be the extremal witnesses. -/
theorem original_again {U : Type} {q : Skip.Mask → Bool → U} {t : Tree U}
    (cert : Five.certified q t)
    (a : q Skip.normal true ≠ q Skip.normal false)
    (b : q Skip.only16 true ≠ q Skip.both true) {x y : ℝ}
    (leftRun : Five.run Skip.normal false x) (rightRun : Five.run Skip.only16 true y) :
    trail t x ≠ trail t y := by
  obtain ⟨i,j,I,J,u,U',X⟩ := FixedList.left_pair
  obtain ⟨k,l,K,L,V,v,Y⟩ := FixedList.right_pair
  obtain ⟨oi,_,hi⟩ := cert _ _ _ I
  obtain ⟨oj,_,hj⟩ := cert _ _ _ J
  obtain ⟨ok',_,hk⟩ := cert _ _ _ K
  obtain ⟨ol,_,hl⟩ := cert _ _ _ L
  have sep : separates t i j k l := ⟨oi,oj,ok',ol,by rwa [hi,hj],by rwa [hk,hl]⟩
  have n : narrow i j k l := ⟨u,by linarith,v,X,Y⟩
  exact extra_law U t _ _ _ _ n sep x y
    ⟨(cert _ _ _ leftRun).1,(cert _ _ _ rightRun).1⟩
    ⟨MustAsk.tiny leftRun J rfl,MustAsk.tiny rightRun K rfl⟩
    ((cert _ _ _ leftRun).2.1.trans_lt Five.bank_cap)

/-- The threshold expressed in the original mask and source vocabulary. -/
def certifiedPlus (a : ℝ) (t : Tree Bool) :=
  ∀ m j x, Five.run m j x → ok t x ∧ eval t x=answer (site m j) ∧ fees t x≤Payout.budget m+a

theorem original_budget (m : Skip.Mask) (j : Bool) : money (site m j) = Payout.budget m := by
  rcases m with ⟨x,y⟩
  cases x <;> cases y <;> cases j <;> rfl

theorem paid_iff (a : ℝ) (t : Tree Bool) : certifiedPlus a t ↔ funded actual money a t := by
  constructor
  · rintro h _ x ⟨m,j,rfl,r⟩
    rw [original_budget]
    exact h m j x r
  · intro h m j x r
    have z := h (site m j) x ⟨m,j,rfl,r⟩
    rwa [original_budget] at z

theorem actual_threshold (a : ℝ) (p : edges actual b c d e) :
    (∃ t : Tree Bool, certifiedPlus a t ∧
      ∃ x y, Five.run Skip.normal false x ∧ Five.run Skip.only16 true y ∧
        trail t x=trail t y) ↔ price b c d e ≤ Payout.budget Skip.normal + a := by
  constructor
  · rintro ⟨t,cert,x,y,X,Y,tie⟩
    apply (threshold_law actual actual_boxed money actual_money _ _ _ _ p a).mp
    exact ⟨t,(paid_iff a t).mp cert,x,⟨Skip.normal,false,rfl,X⟩,y,⟨Skip.only16,true,rfl,Y⟩,tie⟩
  intro hi
  obtain ⟨t,r,eq⟩ := enough_money actual_boxed actual_money p hi
  have X := Five.quiet_ok Skip.normal false
  have Y := Five.quiet_ok Skip.only16 true
  exact ⟨t,(paid_iff a t).mpr r,_,_,X,Y,
    eq _ ⟨Skip.normal,false,rfl,X⟩ _ ⟨Skip.only16,true,rfl,Y⟩⟩

def front : Site → Bool
  | A | B => false
  | _ => true
def back : Site → Bool
  | E => true
  | _ => false

theorem flat_route (h : boxed s) (p : edges s b c d e) (i : Site) (x : ℝ) (X : x ∈ s i) :
    (bit (gate b c) x = front i ∧ clear (gate b c) x) ∧
    (bit (gate d e) x = back i ∧ clear (gate d e) x) := by
  obtain ⟨u,v,w,z⟩ := bounds h p
  obtain ⟨ub,lc,ud,le⟩ := p
  have L : b<c := by linarith
  have R : d<e := by linarith
  have hx := h.2 i x X
  cases i <;> rw [box] at hx
  · exact ⟨left L (by linarith),left R (by linarith)⟩
  · exact ⟨left L (ub.1 X),left R (by linarith)⟩
  · exact ⟨right L (lc.1 X),left R (by linarith)⟩
  · exact ⟨right L (by linarith),left R (ud.1 X)⟩
  · exact ⟨right L (by linarith),right R (le.1 X)⟩

theorem flat_law : FlatLaw := by
  intro s h m n a
  constructor
  · intro okPair
    obtain ⟨b,c,d,e,p⟩ := edge_law s h
    have value := required h p okPair
    refine ⟨gate b c,gate d e,?_,?_⟩
    · intro i x X
      obtain ⟨⟨u,v⟩,⟨w,z⟩⟩ := flat_route h p i x X
      have t : (gate b c).fee + (gate d e).fee ≤ m i + a :=
        value.trans (add_le_add_left (n.2.2 i) a)
      cases i <;> simp [answer,fixedTree,ok,eval,fees,ProbeTree.next,u,v,w,z,front,back,t]
    · intro i x X
      obtain ⟨⟨u,_⟩,⟨w,_⟩⟩ := flat_route h p i x X
      cases i <;> simp [report,fixedTree,trail,fees,ProbeTree.next,u,w,front,back]
  · rintro ⟨p,q,P,paths⟩
    apply some_shared h
    exact ⟨_,P,fun x X y Y => (paths C x X).1.trans (paths D y Y).1.symm⟩

/- Exact contacts for the supplied masks. A slope update reverses the
previous bound. Onset and ripple can be chosen afresh on each pulse. -/
def corner (hi : Bool) (n : Nat) := if hi then Tubes.rate n else -Tubes.rate n
def prior (r : Travel.Mode) (hi : Bool) := if r = .slope then !hi else hi
def side (hi : Bool) (x bound : ℝ) := if hi then x≤bound else bound≤x
def wing (m : Skip.Mask) (j : Bool) : Nat → Bool → ℝ
  | 0,_ => 0
  | n+1,hi =>
    let r := Reflow.route m n
    let u := Drain.speed * wing m j n (prior r hi) + Tracks.source j
    Reflow.evolve r (1 + corner hi 1000) (corner hi 500) u

theorem corner_ok (hi : Bool) (n : Nat) : |corner hi n| ≤ Tubes.rate n := by
  have z : 0 ≤ Tubes.rate n :=
    div_nonneg (Nat.cast_nonneg _) Tubes.scale_pos.le
  cases hi <;> simp [corner,abs_of_nonneg z]

theorem push_side (r : Travel.Mode) (hi : Bool) {x y t z : ℝ}
    (h : side (prior r hi) x y) (l : |t-1| ≤ Tubes.rate 1000) (u : |z| ≤ Tubes.rate 500) :
    side hi (Reflow.evolve r t z x)
      (Reflow.evolve r (1+corner hi 1000) (corner hi 500) y) := by
  rw [abs_le] at l u
  cases r <;> cases hi <;> simp [prior,side,corner,Reflow.evolve,Travel.act] at h ⊢ <;> linarith

theorem pulse (m : Skip.Mask) (j : Bool) {t z : Nat → ℝ} (ht : Travel.permitted t)
    (hz : Reflow.errors 500 z) (i : Nat) (l : i<17) :
    Skip.level m (Tracks.source j) t z (i+1) =
      Reflow.evolve (Reflow.route m i) (t i) (z i)
        (Drain.speed * Skip.level m (Tracks.source j) t z i + Tracks.source j) := by
  exact Reflow.form (((Tracks.path m j ht hz).1 i l).1)

theorem bound_wing (m : Skip.Mask) (j : Bool) {t z : Nat → ℝ} (ht : Travel.permitted t)
    (hz : Reflow.errors 500 z) (n : Nat) (hn : n≤17) (hi : Bool) :
    side hi (Skip.level m (Tracks.source j) t z n) (wing m j n hi) := by
  induction n generalizing hi with
  | zero => cases hi <;> simp [side,Skip.level,wing]
  | succ n ih =>
    rw [pulse m j ht hz n hn,wing]
    apply push_side _ hi _ (ht n) (hz n)
    have h := ih (by omega) (prior (Reflow.route m n) hi)
    have pos : 0 ≤ Drain.speed := by norm_num [Drain.speed,Tubes.rate,Cross.splitRate,Tubes.S]
    unfold side at h ⊢
    split at h <;> simp_all only [ite_true,ite_false,Bool.false_eq_true] <;>
      exact add_le_add_left (mul_le_mul_of_nonneg_left h pos) _

theorem depends (m : Skip.Mask) (f : ℝ) {t z u v : Nat → ℝ} (n : Nat)
    (h : ∀ i, i<n → u i=t i ∧ v i=z i) :
    Skip.level m f u v n = Skip.level m f t z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Skip.level, Skip.level, ih (fun i l => h i (by omega)),
      (h n (Nat.lt_succ_self _)).1,(h n (Nat.lt_succ_self _)).2]

theorem realize_wing (m : Skip.Mask) (j : Bool) (n : Nat) (hn : n≤17) (hi : Bool) :
    ∃ t z, Travel.permitted t ∧ Reflow.errors 500 z ∧
      Skip.level m (Tracks.source j) t z n = wing m j n hi := by
  induction n generalizing hi with
  | zero =>
    exact ⟨fun _ => 1, fun _ => 0,fun _ => by norm_num [Tubes.rate,Tubes.S],
      fun _ => by norm_num [Tubes.rate,Tubes.S],rfl⟩
  | succ n ih =>
    obtain ⟨t,z,T,Z,H⟩ := ih (by omega) (prior (Reflow.route m n) hi)
    let u : Nat → ℝ := fun i => if i=n then 1+corner hi 1000 else t i
    let v : Nat → ℝ := fun i => if i=n then corner hi 500 else z i
    have U : Travel.permitted u := by
      intro i
      by_cases e : i=n
      · simpa [u,e] using corner_ok hi 1000
      · simpa [u,e] using T i
    have V : Reflow.errors 500 v := by
      intro i
      by_cases e : i=n
      · simpa [v,e] using corner_ok hi 500
      · simpa [v,e] using Z i
    have earlier : Skip.level m (Tracks.source j) u v n = Skip.level m (Tracks.source j) t z n := by
      apply depends
      intro i il
      simp [u,v,Nat.ne_of_lt il]
    refine ⟨u,v,U,V,?_⟩
    rw [pulse m j U V n hn,earlier,H,wing]
    simp only [u,v,ite_true]

theorem attained (m : Skip.Mask) (j hi : Bool) : Five.run m j (wing m j 17 hi) :=
  realize_wing m j 17 (Nat.le_refl _) hi

theorem exact_side {m : Skip.Mask} {j : Bool} {x : ℝ} (r : Five.run m j x) (hi : Bool) :
    side hi x (wing m j 17 hi) := by
  obtain ⟨t,z,T,Z,rfl⟩ := r
  exact bound_wing m j T Z 17 le_rfl hi

def bEdge := wing Skip.normal true 17 true
def cEdge := wing Skip.normal false 17 false
def dEdge := wing Skip.only16 true 17 true
def eEdge := wing Skip.both true 17 false

theorem enclosure {m : Skip.Mask} {j : Bool} {x : ℝ} (r : Five.run m j x) :
    Tubes.holds (Tracks.band m j) x := by
  obtain ⟨t,z,T,Z,rfl⟩ := r
  exact (Tracks.path m j T Z).2

theorem measured_edges : edges actual bEdge cEdge dEdge eEdge := by
  have Bm : bEdge ∈ actual B := ⟨Skip.normal,true,rfl,attained _ _ _⟩
  have Cm : cEdge ∈ actual C := ⟨Skip.normal,false,rfl,attained _ _ _⟩
  have Dm : dEdge ∈ actual D := ⟨Skip.only16,true,rfl,attained _ _ _⟩
  have Em : eEdge ∈ actual E := ⟨Skip.both,true,rfl,attained _ _ _⟩
  refine ⟨⟨?_, fun _ h => h Bm⟩,⟨?_,fun _ h => h Cm⟩,
    ⟨?_,fun _ h => h Dm⟩,⟨?_,fun _ h => h Em⟩⟩
  · rintro x ⟨⟨a,b⟩,j,e,h⟩
    cases a <;> cases b <;> cases j <;> simp [site] at e
    exact exact_side h true
  · rintro x ⟨⟨a,b⟩,j,e,h⟩
    cases a <;> cases b <;> cases j <;> simp [site] at e
    exact exact_side h false
  · rintro x ⟨⟨a,b⟩,j,e,h⟩
    cases a <;> cases b <;> cases j <;> simp [site] at e
    · have h1 := (enclosure h).2
      have h2 := (enclosure (attained Skip.only16 true true)).1
      change x ≤ wing Skip.only16 true 17 true
      norm_num [Tracks.band,Tubes.S,Skip.only16] at h1 h2
      unfold Skip.only16
      linarith only [h1,h2]
    exact exact_side h true
  · rintro x ⟨⟨a,b⟩,j,e,h⟩
    cases a <;> cases b <;> cases j <;> simp [site] at e
    · have h1 := (enclosure h).1
      have h2 := (enclosure (attained Skip.both true false)).2
      change wing Skip.both true 17 false ≤ x
      norm_num [Tracks.band,Tubes.S,Skip.both] at h1 h2
      unfold Skip.both
      linarith only [h1,h2]
    exact exact_side h false

def supplement := price bEdge cEdge dEdge eEdge - Payout.budget Skip.normal

theorem exact_supplement (a : ℝ) :
    (∃ t : Tree Bool, certifiedPlus a t ∧
      ∃ x y, Five.run Skip.normal false x ∧ Five.run Skip.only16 true y ∧
        trail t x=trail t y) ↔ supplement ≤ a := by
  rw [actual_threshold a measured_edges,supplement]
  exact sub_le_iff_le_add'.symm

set_option maxHeartbeats 6000000 in
theorem precise :
    (0.005092687910083:ℝ) < supplement ∧ supplement < 0.005092687910084 := by
  norm_num [supplement,price,cut,bEdge,cEdge,dEdge,eEdge,wing,prior,
    Reflow.route,Reflow.evolve,Travel.act,corner,Skip.mode,Travel.plan,
    Skip.off,Skip.normal,Skip.both,Skip.only16,Tracks.source,Leaky.a,Leaky.b,
    FirstBits.slow,FirstBits.fast,Ledger.bank,Rhythm.lo,Rhythm.hi,
    Drain.speed,Cross.splitRate,Tubes.rate,Tubes.S,Payout.budget,Reset.credits,
    Skip.moves,unitPrice,mc2,noise4,noise,kB]

end SharedYes
