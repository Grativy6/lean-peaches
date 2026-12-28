import OneWire
namespace Lamps.Four

/- Two early lamps hidden from the selector are numbered first. -/
def reads (h : Nat) (p : Plan) := ∀ x y : Word, x.drop h=y.drop h → p.pick x=p.pick y
def room (n h : Nat) := ∃ q p, valid n 6 q p ∧ reads h p
def v0 (v : Word) := false::false::v
def vl (v : Word) := true::false::v
def vr (v : Word) := false::true::v
def vt (v : Word) := true::true::v

abbrev Score := Word → Nat
def block (f : Score) (v : Word) := f (v0 v)+f (vl v)+(f (vr v)+f (vt v))
def A (f : Score) (v : Word) := if f (v0 v)=1 ∧ 2≤block f v then 1 else 0
def B (f : Score) (v : Word) := if f (vl v)=1 ∧ f (vr v)=1 ∧ f (vt v)=1 then 1 else 0
def D (f : Score) (v : Word) := if block f v≤1 then 1 else 0
def thin (f : Score) := ∀ u v, below u v → u≠v → f v=1 → f u=0

theorem middle_bound (d : Nat) (g : Score) (T : thin g) (S : ∀ v,g v≤1) : mass d g ≤ seats d 0 := by
  apply compare_cube
  intro b n c H
  by_cases z : n=0
  · subst n; exact Nat.le_refl _
  have E := H.center
  refine Nat.le_trans (m:=1) ?_ ?_
  · apply separate (paint:=fun _ => 0) (by intros; apply S) (by intros; decide)
    intro i j I J X Y
    have N : c i ≠ c j := by
      intro e
      have W := (H.size i (by omega)).2
      rw [e,(H.size j J).2] at W
      omega
    have := T _ _ (H.nest _ _ (by omega) J) N Y
    omega
  · apply segment (b:=low d 0-b) (by unfold low; omega)
    intro i I J
    unfold low at I J
    have W := (H.size i (by omega)).2
    apply Nat.le_of_eq
    symm
    apply active
    unfold layer low
    omega

theorem mass_le {f g : Score} (d : Nat) (h : ∀ x : Word,x.length=d → f x≤g x) :
    mass d f≤mass d g := by
  induction d generalizing f g with
  | zero => exact h [] rfl
  | succ d ih =>
    apply ih
    intro x L
    apply Nat.add_le_add <;> apply h <;> simp [L]

theorem base4 {f : Score} {v : Word} (L : v.length=4) (U : f v=1) : 1≤mass 4 f := by
  have Z := unit v
  rw [L] at Z
  rw [←Z]
  apply mass_le
  intro x _
  by_cases e : x=v
  · subst x;rw [U];apply small
  · simp [ind,e]

def inclB : Word → Word → Bool
  | [],_ => true
  | _::_,[] => false
  | a::x,b::y => (!a || b) && inclB x y

theorem covered (x y : Word) (L : inclB x y=true) : below x y := by
  induction x generalizing y with
  | nil => rintro (_|i) H <;> cases H
  | cons a x ih =>
    cases y with
    | nil => cases L
    | cons b y =>
      rw [inclB,Bool.and_eq_true] at L
      exact extend (by cases a <;> cases b <;> simp_all) (ih y L.2)

theorem double_count (v : Word) :
    mass v.length (fun x => if inclB x v then 1 else 0) = 2^wt v := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    cases b
    · rw [List.length_cons,mass,mass_add,wt]
      simp only [inclB,Bool.not_false,Bool.not_true,Bool.false_or,Bool.true_or,Bool.true_and,
        Bool.false_and,Bool.false_eq_true,ite_false,mass_zero,Nat.add_zero,ih]
    · rw [List.length_cons,mass,mass_add,wt,Nat.pow_succ,Nat.mul_two]
      simp only [inclB,Bool.or_true,Bool.true_and,ih]

def void4 : Word := List.replicate 4 false
theorem none_lit (v : Word) : below void4 v := by
  intro i H
  have E : true∈void4 := by
    unfold litAt at H
    by_cases j : i<void4.length
    · rw [List.getElem?_eq_getElem j] at H
      have h : void4[i]=true := H
      exact h ▸ List.getElem_mem j
    · rw [List.getElem?_eq_none (by omega)] at H
      cases H
  simp [void4] at E

theorem only_blank (v : Word) (L : v.length=4) (Z : wt v=0) : v=void4 := by
  have H (w : Word) (E : wt w=0) : w=List.replicate w.length false := by
    induction w with
    | nil => rfl
    | cons a x ih =>
      cases a
      · rw [List.length_cons,List.replicate_succ,←ih E]
      · rw [wt] at E;omega
  simpa [L,void4] using H v Z

theorem priceB (f : Score)
    (fall : ∀ u v, below u v → u≠v → B f v=1 → D f u=1) :
    mass 4 (B f)≤3+mass 4 (D f) := by
  have ex (v : Word) (E : B f v=1) : D f v=0 := by
    unfold B at E
    unfold D block
    split at E <;> split <;> omega
  have S (x) : B f x≤1 := by unfold B; split <;> decide
  have K : mass 4 (B f) ≤ 6 := by
    apply middle_bound 4
    · intro u v L N V
      have Z := fall u v L N V
      by_cases H : B f u=1
      · have := ex _ H
        omega
      · have := S u
        omega
    · exact S
  by_cases big : 3≤mass 4 (D f)
  · omega
  have R (v : Word) (L : v.length=4) (U : B f v=1) : wt v<2 := by
    have F := double_count v
    have E := unit v
    rw [L] at F E
    have G : 2^wt v ≤ mass 4 (D f)+1 := by
      rw [←E,←F,←mass_add]
      apply mass_le
      intro x _
      split
      · rename_i H
        by_cases e : x=v
        · subst x; simp [ind]
        · rw [fall x v (covered _ _ H) e U]
          omega
      · omega
    by_cases h : wt v<2
    · exact h
    · have Y : 4≤2^wt v := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 2≤wt v by omega)
      omega
  by_cases Z : D f void4=1
  · have C : mass 4 (B f) ≤ mass 4 (tag 1) := by
      apply mass_le
      intro v L
      by_cases U : B f v=1
      · have r := R v L U
        have P : wt v=1 := by
          by_cases t : wt v=1
          · exact t
          rw [only_blank v L (by omega)] at U
          have := ex _ U
          omega
        simp [tag,P,U]
      · have := S v
        omega
    change mass 4 (B f) ≤ 4 at C
    have := base4 (v:=void4) rfl Z
    omega
  · have G : mass 4 (B f) ≤ mass 4 (ind [void4]) := by
      apply mass_le
      intro v _
      by_cases e : void4=v
      · rw [←e,found.mpr (by simp)]
        unfold B
        split <;> decide
      have N : B f v ≠ 1 := fun H => Z (fall _ _ (none_lit v) e H)
      have := S v
      omega
    have H : mass 4 (ind [void4])=1 := unit void4
    omega

def limited (f : Score) :=
  ∀ x y z : Word, below x y → x≠y → below y z → y≠z → y.drop 2=z.drop 2 →
    f y=1 → f z=1 → f x=0

theorem constrained {n p} (G : safe n p) (R : reads 2 p) :
    limited (ind (rows n p)) := by
  intro x y z H N K M E Y Z
  by_cases X : x∈rows n p
  · have F := (bridge G X (found.mp Y) H N).1
    have T := (bridge G (found.mp Y) (found.mp Z) K M).2
    rw [R y z E] at F
    exact Bool.noConfusion (F.symm.trans T)
  simp [ind,X]

theorem first_row {f : Score} (G : limited f) (S : ∀ x,f x≤1) : thin (A f) := by
  intro u v I N H
  unfold A at H ⊢
  split at H
  · rename_i h
    obtain ⟨V,W⟩ := h
    unfold block at W
    have J : below (v0 u) (v0 v) := extend (fun t => t) (extend (fun t => t) I)
    have K : v0 u≠v0 v := by simp [v0,N]
    have Y : f (v0 u)=0 := by
      have E := G _ _ (vl v) J K (extend (by simp) (extend (by simp) (fun _ t => t)))
        (by simp [v0,vl]) rfl V
      have F := G _ _ (vr v) J K (extend (by simp) (extend (by simp) (fun _ t => t)))
        (by simp [v0,vr]) rfl V
      have T := G _ _ (vt v) J K (extend (by simp) (extend (by simp) (fun _ t => t)))
        (by simp [v0,vt]) rfl V
      have L := S (vl v)
      have R := S (vr v)
      have P := S (vt v)
      omega
    simp [Y]
  · contradiction

theorem second_row {f : Score} (G : limited f) (S : ∀ x,f x≤1) (u v : Word)
    (I : below u v) (N : u≠v) (H : B f v=1) : D f u=1 := by
  unfold B at H
  split at H
  · rename_i h
    obtain ⟨L,R,T⟩ := h
    have leftTop : below (vl v) (vt v) := extend (by simp) (extend (by simp) (fun _ t => t))
    have rightTop : below (vr v) (vt v) := extend (by simp) (extend (by simp) (fun _ t => t))
    have Z := G (v0 u) (vl v) (vt v) (extend (by simp) (extend (by simp) I))
      (by simp [v0,vl]) leftTop (by simp [vl,vt]) rfl L T
    have X := G (vl u) (vl v) (vt v) (extend (by simp) (extend (by simp) I))
      (by simp [vl,N]) leftTop (by simp [vl,vt]) rfl L T
    have Y := G (vr u) (vr v) (vt v) (extend (by simp) (extend (by simp) I))
      (by simp [vr,N]) rightTop (by simp [vr,vt]) rfl R T
    simp [D,block,Z,X,Y,S]
  · contradiction

theorem per_row {f : Score} (S : ∀ x,f x≤1) (v : Word) :
    block f v + D f v ≤ 2 + A f v + B f v := by
  have L := S (vl v)
  have R := S (vr v)
  have T := S (vt v)
  have Z := S (v0 v)
  unfold D A B block
  split <;> split <;> split <;> omega

theorem limit {n : Nat} (H : room n 2) : n≤41 := by
  obtain ⟨_,p,⟨W,_,C⟩,R⟩ := H
  let f := ind (rows n p)
  have S : ∀ x, f x≤1 := small _
  have T := constrained (necessary C) R
  have F := middle_bound 4 _ (first_row T S) (by intro;unfold A;split <;> decide)
  have J := priceB f (second_row T S)
  have K : mass 4 (fun v => block f v + D f v) ≤ mass 4 (fun v => 2 + A f v + B f v) :=
    mass_le 4 (fun v _ => per_row S v)
  rw [mass_add,mass_add,mass_add,constant] at K
  change mass 6 f + mass 4 (D f) ≤ 32 + mass 4 (A f) + mass 4 (B f) at K
  have E : mass 6 f = n := by
    refine (number (unique_rows (necessary C)) ?_).trans (count n p)
    intro x M
    rw [←(get M).2]
    exact W _ (get M).1
  change mass 4 (A f) ≤ 6 at F
  omega

def twice (f : Score) (v : Word) :=
  if f (false::v)=1 ∧ f (true::v)=1 then 1 else 0

theorem extra {n p} (G : safe n p) (R : reads 1 p) : thin (twice (ind (rows n p))) := by
  intro u v I N V
  unfold twice at V ⊢
  split at V
  · rename_i K
    split
    · rename_i E
      have F := (bridge G (found.mp E.1) (found.mp K.1) (extend (by simp) I) (by simp [N])).1
      have P := (bridge G (found.mp K.1) (found.mp K.2)
        (extend (by simp) (fun _ t => t)) (by simp)).2
      rw [R (false::v) (true::v) rfl] at F
      exact False.elim (Bool.noConfusion (F.symm.trans P))
    · rfl
  · contradiction

theorem five {n : Nat} (H : room n 1) : n≤42 := by
  obtain ⟨_,p,⟨W,_,C⟩,R⟩ := H
  let f := ind (rows n p)
  have S : ∀ x, f x≤1 := small _
  have G := necessary C
  have T : thin (twice f) := extra G R
  have L : mass 5 (twice f)≤10 :=
    middle_bound 5 _ T (by intro;unfold twice;split <;> decide)
  have J : mass 6 f ≤ mass 5 (fun x => 1+twice f x) := by
    change mass 5 (fun x => f (false::x) + f (true::x)) ≤ _
    apply mass_le
    intro x _
    have X := S (false::x)
    have Y := S (true::x)
    unfold twice;split <;> omega
  rw [mass_add,constant] at J
  have E : mass 6 f=n := by
    refine (number (unique_rows G) ?_).trans (count n p)
    intro x M
    rw [←(get M).2]
    exact W _ (get M).1
  omega

end Lamps.Four
