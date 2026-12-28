import ClosingTime
import CherryPicker
import MissingPeach.Lists

namespace LastCrate

def both (p q : Prop) := p ∧ q
def iffP (p q : Prop) := p ↔ q
def implies (p q : Prop) := p → q
def deny (p : Prop) := ¬ p
def allN (p : Nat → Prop) := ∀ i, p i
def positive (i : Nat) := 0 < i
def more (i : Nat) := i+1
def smaller (i j : Nat) := min i j
def eqN (i j : Nat) := i = j
def leN (i j : Nat) := i ≤ j
def mulN (i j : Nat) := i*j
def minus (i j : Nat) := i-j

open ClosingTime CherryPicker

def BookSize (d m : Nat) :=
  ∃ mark : Book → Fin m, ClosingTime.Detects d mark

def TrialSize (n k m : Nat) :=
  ∃ tag : Batch → Fin m, Works n k tag Hidden ∧ Works n k tag Inflated

-- Both complete inputs precede either loss. All permitted losses may occur together.
def Joint (d n k m : Nat) :=
  ∃ (tag : Book → Batch → Fin m)
    (intact hidden raised : Fin m → Book → Report → Bool),
    ∀ x z y r, ClosingTime.Possible d x y → Valid n k z r →
      (intact (tag x z) y r = true ↔ x = y) ∧
      (hidden (tag x z) y r = true ↔ Hidden z r) ∧
      (raised (tag x z) y r = true ↔ Inflated z r)

def eachBatch (p : Batch → Prop) := ∀ x, p x
def eachReport (p : Report → Prop) := ∀ r, p r
def truth := CherryPicker.Truth
def size (x : Batch) := x.length
def passes (x : Batch) := x.count true
def fails := CherryPicker.failures
def wins := CherryPicker.wins
def losses := CherryPicker.losses
def gaps := CherryPicker.gaps
def shown := CherryPicker.shown

def allType (p : Type → Prop) := ∀ A, p A
def allOf (A : Type) (p : A → Prop) := ∀ i, p i
def someOf (A : Type) (p : A → Prop) := ∃ i, p i
def apart (A : Type) (a b : A) := a ≠ b
def eachTag (A : Type) (p : (List A → Bool) → Prop) := ∀ tag, p tag

open MissingPeach
def eachHistory (A : Type) (p : History A → Prop) := ∀ h, p h
def detect (A : Type) (tag : List A → Bool) :=
  MissingPeach.Detects (observe tag) History.lost
def deleted (A : Type) (h : History A) := h.lost.isSome = true
def absent (A : Type) (h : History A) (a : A) := a ∉ h.after
def possible (A : Type) (tag : List A → Bool) (h : History A) (a : A) :=
  MissingPeach.Possible (observe tag) History.lost (observe tag h) (some a)
def knowsLoss (A : Type) (tag : List A → Bool) (h : History A) :=
  Knows (observe tag) (fun g => g.lost.isSome) (observe tag h) true
def knowsWho (A : Type) (tag : List A → Bool) (h : History A) (a : A) :=
  Knows (observe tag) History.lost (observe tag h) (some a)
def allP (p : Prop → Prop) := ∀ X, p X

def residue (x y : Nat) := (x+5*y)%13
def distance (x y u v : Nat) := (x-u)+(u-x)+(y-v)+(v-y)

def within (n : Nat) (x : Book) (z : Batch) (y : Book) (r : Report) :=
  ClosingTime.Possible 4 x y ∧ Valid n 4 z r ∧ x.length - y.length + gaps r ≤ 4

def SharedFour (n m : Nat) :=
  ∃ tag : Book → Batch → Fin m, ∀ x z x' z' y r,
    within n x z y r → within n x' z' y r → tag x z = tag x' z' →
    ((x = y ↔ x' = y) ∧ (Hidden z r ↔ Hidden z' r) ∧ (Inflated z r ↔ Inflated z' r))

def BookLaw : Prop :=
allN (fun d => allN (fun m =>
  iffP (BookSize d m) (leN (more d) m)))

def TrialLaw : Prop :=
allN (fun n => allN (fun k => allN (fun m =>
  implies (positive n)
    (iffP (TrialSize n k m) (leN (smaller (more k) n) m)))))

def PackLaw : Prop :=
allN (fun d => allN (fun n => allN (fun k => allN (fun m =>
  implies (positive n)
    (iffP (Joint d n k m) (leN (mulN (more d) (smaller (more k) n)) m))))))

def SizeLaw : Prop :=
both (Joint 4 17 4 25) (deny (Joint 4 17 4 24))

def RateLaw : Prop :=
eachBatch (fun x => eachReport (fun r =>
  implies (truth x r)
    (iffP (eqN (mulN (wins r) (size x)) (mulN (passes x) (shown r)))
      (eqN (mulN (losses r) (gaps r)) (mulN (minus (fails x) (losses r)) (shown r))))))

def PossibleLaw : Prop :=
allType (fun A => eachTag A (fun tag => eachHistory A (fun h =>
  implies (detect A tag) (implies (deleted A h)
    (allOf A (fun a => iffP (possible A tag h a) (absent A h a)))))))

def IdentityLaw : Prop :=
allType (fun A => eachTag A (fun tag => eachHistory A (fun h =>
  implies (detect A tag) (implies (deleted A h)
    (iffP (both (knowsLoss A tag h) (deny (someOf A (fun a => knowsWho A tag h a))))
          (someOf A (fun a => someOf A (fun b =>
            both (apart A a b) (both (absent A h a) (absent A h b))))))))))

def WitnessLaw : Prop :=
iffP IdentityLaw (allP (fun P => implies (deny (deny P)) P))

def ResidueLaw : Prop :=
allN (fun x => allN (fun y => allN (fun u => allN (fun v =>
  implies (leN (distance x y u v) 4)
    (implies (eqN (residue x y) (residue u v))
      (both (eqN x u) (eqN y v)))))))

def SharedLaw : Prop :=
allN (fun n => allN (fun m =>
  implies (leN 5 n)
    (iffP (SharedFour n m) (leN 13 m))))

theorem book_law : BookLaw := by
  intro d m
  exact ClosingTime.minimum d m

theorem trial_law : TrialLaw := by
  intro n k m hn
  exact CherryPicker.both_iff n k m hn

theorem possible_law : PossibleLaw := by
  intro A tag h d yes a
  exact MissingPeach.possible_iff_absent d h yes a

theorem identity_law : IdentityLaw := by
  intro A tag h d yes
  exact MissingPeach.ambiguous_here_iff d h yes

theorem rate_law : RateLaw := by
  intro x r t
  obtain ⟨total, bound, _, _, pass⟩ := CherryPicker.totals t
  have addback := Nat.sub_add_cancel bound
  unfold iffP eqN mulN wins losses shown gaps fails minus size passes
  have left := congrArg (fun u => u * CherryPicker.shown r) pass
  have right := congrArg (fun u => CherryPicker.losses r * u) total
  have missingEq := congrArg (fun u => u * CherryPicker.shown r) addback
  have pub : (CherryPicker.wins r + CherryPicker.losses r) * x.length =
      x.length * CherryPicker.shown r := Nat.mul_comm _ _
  simp only [Nat.mul_add, Nat.add_mul] at left right missingEq pub
  omega

theorem full_report (n k i : Nat) (hn : 0 < n) (hi : i < states n k) :
    ∃ r, Valid n k (stair n i) r := by
  let x := stair n i
  have sz : x.length = n := by
    unfold states at hi
    simp [x, stair]
    omega
  have full (z : Batch) : Truth z (z.map some) := by
    induction z with
    | nil => exact .nil
    | cons b tail ih => exact .keep b ih
  have openSlots : CherryPicker.gaps (x.map some) = 0 := by
    apply List.count_eq_zero_of_not_mem
    simp
  have nonempty := (CherryPicker.totals (full x)).1
  rw [openSlots, Nat.add_zero, sz] at nonempty
  exact ⟨x.map some, sz, full x, by rw [nonempty]; exact hn, by rw [openSlots]; omega⟩

/-- Each pair gets its own common visible report. It need not work for all pairs. -/
theorem trial_pair {n k i j : Nat} (hn : 0 < n) (hi : i < states n k)
    (hj : j < states n k) :
    ∃ r, Valid n k (stair n i) r ∧ Valid n k (stair n j) r ∧
      ((Hidden (stair n i) r ↔ Hidden (stair n j) r) → i = j) := by
  rcases Nat.lt_trichotomy i j with lt|e|gt
  · unfold states at hj
    obtain ⟨a,b,neg,pos,_⟩ :=
      CherryPicker.opposite (N:=n) (k:=k) lt (by omega) (by omega) (by omega)
    exact ⟨_,a,b,fun same => False.elim (neg (same.mpr pos))⟩
  · subst j
    obtain ⟨r,good⟩ := full_report n k i hn hi
    exact ⟨r,good,good,fun _ => rfl⟩
  · unfold states at hi
    obtain ⟨b,a,neg,pos,_⟩ :=
      CherryPicker.opposite (N:=n) (k:=k) gt (by omega) (by omega) (by omega)
    exact ⟨_,a,b,fun same => False.elim (neg (same.mp pos))⟩

theorem book_pair {d i j : Nat} (hi : i < d+1) (hj : j < d+1) :
    ∃ y, ClosingTime.Possible d (List.range i) y ∧ ClosingTime.Possible d (List.range j) y ∧
      ((List.range i = y ↔ List.range j = y) → i = j) := by
  refine ⟨List.range (min i j),
    ⟨List.nodup_range, List.range_sublist.mpr (Nat.min_le_left _ _), by simp; omega⟩,
    ⟨List.nodup_range, List.range_sublist.mpr (Nat.min_le_right _ _), by simp; omega⟩,?_⟩
  intro eq
  rcases Nat.le_total i j with le|le
  · have h := eq.mp (congrArg List.range (Nat.min_eq_left le).symm)
    simpa [Nat.min_eq_left le] using (congrArg List.length h).symm
  · have h := eq.mpr (congrArg List.range (Nat.min_eq_right le).symm)
    simpa [Nat.min_eq_right le] using congrArg List.length h

theorem joint_needed {d n k m : Nat} (hn : 0 < n) (pack : Joint d n k m) :
    (d+1) * states n k ≤ m := by
  obtain ⟨tag,a,b,c,ok⟩ := pack
  let width := states n k
  have pos : 0 < width := by unfold width states; omega
  let f : Fin ((d+1)*width) → Fin m :=
    fun x => tag (List.range (x.val / width)) (stair n (x.val % width))
  have inj : Function.Injective f := by
    intro x z same
    obtain ⟨y,ax,az,e⟩ := book_pair ((Nat.div_lt_iff_lt_mul pos).mpr x.isLt)
      ((Nat.div_lt_iff_lt_mul pos).mpr z.isLt)
    obtain ⟨r,bx,bz,g⟩ := trial_pair hn (Nat.mod_lt x.val pos) (Nat.mod_lt z.val pos)
    obtain ⟨u,v,_⟩ := ok _ _ _ _ ax bx
    obtain ⟨u',v',_⟩ := ok _ _ _ _ az bz
    change tag _ _ = tag _ _ at same
    rw [same] at u v
    have div := e (u.symm.trans u')
    have rem := g (v.symm.trans v')
    apply Fin.ext
    calc
      x.val = width * (x.val / width) + x.val % width := (Nat.div_add_mod _ _).symm
      _ = width * (z.val / width) + z.val % width := by rw [div, rem]
      _ = z.val := Nat.div_add_mod _ _
  have distinct : ((List.finRange _).map f).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange _).imp inj.ne)
  have incl : (List.finRange _).map f ⊆ List.finRange m := fun i _ => List.mem_finRange i
  simpa [width] using distinct.length_le_of_subset incl

theorem joint_enough {d n k m : Nat} (hn : 0 < n) (lim : (d+1)*states n k ≤ m) :
    Joint d n k m := by
  let u := d+1
  let v := states n k
  have pv : 0 < v := by unfold v states; omega
  obtain ⟨mark, read, intact⟩ := (ClosingTime.minimum d u).mpr (Nat.le_refl _)
  obtain ⟨tag,⟨hid, hh⟩,⟨up,hu⟩⟩ :=
    (CherryPicker.both_iff n k v hn).mpr (Nat.le_refl _)
  let encode (i : Fin u) (j : Fin v) : Fin m :=
    ⟨j.val + v*i.val, by
      have bound : v*(i.val+1) ≤ v*u := Nat.mul_le_mul_left _ i.isLt
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm v u] at bound
      exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le
        ((Nat.add_comm _ _).symm ▸ Nat.add_lt_add_left j.isLt (v*i.val)) bound) lim⟩
  let first (e : Fin m) : Fin u := ⟨(e.val/v)%u, Nat.mod_lt _ (Nat.succ_pos d)⟩
  let second (e : Fin m) : Fin v := ⟨e.val%v, Nat.mod_lt _ pv⟩
  have get1 (i : Fin u) (j : Fin v) : first (encode i j) = i := by
    apply Fin.ext
    change (j.val+v*i.val)/v % u = i.val
    rw [Nat.add_mul_div_left _ _ pv, Nat.div_eq_of_lt j.isLt, Nat.zero_add, Nat.mod_eq_of_lt i.isLt]
  have get2 (i : Fin u) (j : Fin v) : second (encode i j) = j := by
    apply Fin.ext
    change (j.val+v*i.val) % v = j.val
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  refine ⟨fun x z => encode (mark x) (tag z), fun l y _ => read y (first l),
    fun l _ r => hid (second l) r, fun l _ r => up (second l) r, ?_⟩
  intro x z y r a b
  simp only [get1, get2]
  exact ⟨intact _ _ a, hh _ _ b, hu _ _ b⟩

theorem pack_law : PackLaw := by
  intro d n k m hn
  exact ⟨joint_needed hn, joint_enough hn⟩

theorem size_law : SizeLaw := by
  exact ⟨(pack_law _ _ _ _ (by decide : 0 < 17)).mpr (by decide : 25 ≤ 25),
    fun h => (by decide : ¬ 25 ≤ 24) ((pack_law _ _ _ _ (by decide : 0 < 17)).mp h)⟩

/-- Use just the forward part of recovery, avoiding the choice of a decoder. -/
theorem preserved {A : Type} {tag : List A → Bool} (d : detect A tag)
    {g h : History A} (same : observe tag g = observe tag h) :
    g.lost.isSome = h.lost.isSome := by
  obtain ⟨read, ok⟩ := d
  exact (ok g).symm.trans ((congrArg read same).trans (ok h))

def keep {A : Type} (h : History A) : History A :=
  ⟨[],h.after,none,h.clean,fun _ e => by cases e⟩

def headLoss {A : Type} (h : History A) (a : A) (abs : a ∉ h.after) : History A :=
  ⟨[],h.after,some a,h.clean,fun _ e => (Option.some.inj e) ▸ abs⟩

theorem opposite_bit {A : Type} {tag : List A → Bool} (d : detect A tag)
    {h : History A} (yes : deleted A h) : tag h.before = !(tag h.after) := by
  apply Bool.eq_not_of_ne
  intro same
  have e : observe tag h = observe tag (keep h) := Prod.ext rfl same
  have bad : true = false := Eq.trans (Eq.symm yes) (preserved d e)
  cases bad

theorem actual_absent {A : Type} {tag : List A → Bool} (d : detect A tag)
    (h : History A) (yes : deleted A h) (a : A) :
    possible A tag h a ↔ absent A h a := by
  constructor
  · rintro ⟨g, eq, lost⟩
    have s : g.after = h.after := congrArg Prod.fst eq
    change a ∉ h.after
    exact s ▸ (show a ∉ g.after from g.fresh a lost)
  · intro abs
    let g := headLoss h a abs
    have e : tag g.before = !(tag h.after) := opposite_bit d (h:=g) rfl
    exact ⟨g,Prod.ext rfl (e.trans (opposite_bit d yes).symm),rfl⟩

theorem parity_shift {A : Type} (l r : List A) (a : A) :
    parityFrom false (l ++ a :: r) = !(parityFrom false (l ++ r)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => exact congrArg Bool.not ih

theorem usable (A : Type) : detect A parity := by
  refine ⟨fun p => xor p.2 (parity p.1), ?_⟩
  rintro ⟨l,r,_|a,_,_⟩
  · change xor (parity (l ++ r)) (parity (l ++ r)) = false
    cases parity (l ++ r) <;> rfl
  · change xor (parityFrom false (l ++ a :: r)) (parityFrom false (l ++ r)) = true
    rw [parity_shift]
    cases parityFrom false (l ++ r) <;> rfl

/-- A second label is available precisely when P holds. -/
theorem extract (P : Prop) (nn : ¬¬P) (claim : IdentityLaw) : P := by
  let A := Option (PLift P)
  let h : History A := ⟨[],[],some none,List.nodup_nil,fun _ _ => List.not_mem_nil⟩
  have ok := usable A
  have knows : knowsLoss A parity h := by
    refine ⟨⟨h,rfl⟩, ?_⟩
    intro g e
    exact preserved ok e
  have uncertain : ¬ ∃ a, knowsWho A parity h a := by
    rintro ⟨a,_,unique⟩
    apply nn
    intro p
    have u : some (none : A) = some a := unique h rfl
    obtain ⟨k, same, other⟩ :=
      (actual_absent ok h rfl (some ⟨p⟩)).mpr List.not_mem_nil
    have diff := other.symm.trans (unique k same)
    have bad : (some ⟨p⟩ : A) = none := Option.some.inj (diff.trans u.symm)
    cases bad
  obtain ⟨a,b,ne,_⟩ := (claim A parity h ok rfl).mp ⟨knows,uncertain⟩
  cases a with
  | some w => exact w.down
  | none =>
    cases b with
    | some w => exact w.down
    | none => exact False.elim (ne rfl)

theorem witness_law : WitnessLaw := by
  constructor
  · intro result P nn
    exact extract P nn result
  · intro dn A tag h d yes
    constructor
    · rintro ⟨know, noid⟩
      apply dn
      intro single
      apply noid
      have actual : ∃ a, h.lost = some a := by
        cases e : h.lost with
        | none => exact False.elim (Bool.false_ne_true
            ((congrArg Option.isSome e).symm.trans yes))
        | some a => exact ⟨a,rfl⟩
      obtain ⟨a,ha⟩ := actual
      refine ⟨a, ⟨h,rfl⟩, ?_⟩
      intro g e
      have claim : g.lost.isSome = true := know.2 g e
      change g.lost = some a
      cases bEq : g.lost with
      | none => rw [bEq] at claim; contradiction
      | some b =>
        apply congrArg some
        apply dn
        intro diff
        exact single ⟨a,b,fun ne => diff ne.symm,h.fresh _ ha,
          (actual_absent d h yes b).mp ⟨g,e,bEq⟩⟩
    · rintro ⟨a,b,ne,ha,hb⟩
      refine ⟨⟨⟨h,rfl⟩,?_⟩,?_⟩
      · intro g e
        exact (preserved d e).trans yes
      · rintro ⟨x,_,unique⟩
        obtain ⟨g,eq,u⟩ := (actual_absent d h yes a).mpr ha
        obtain ⟨j,eq',v⟩ := (actual_absent d h yes b).mpr hb
        exact ne (Option.some.inj ((u.symm.trans (unique g eq)).trans
          ((unique j eq').symm.trans v)))

theorem residue_law : ResidueLaw := by
  intro x y z t bound same
  unfold leN distance at bound
  unfold eqN residue at same
  unfold both eqN
  have lifts := Nat.mod_add_div (x+5*y) 13
  have lift2 := Nat.mod_add_div (z+5*t) 13
  have cases' : (x+5*y)/13 = (z+5*t)/13 ∨ (x+5*y)/13 = (z+5*t)/13+1 ∨
       (z+5*t)/13 = (x+5*y)/13+1 := by omega
  rcases cases' with a | a | a <;> omega

theorem sufficient_four (n m : Nat) (cap : 13 ≤ m) : SharedFour n m := by
  refine ⟨fun x z => ⟨residue x.length (fails z),
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide : 0 < 13)) cap⟩, ?_⟩
  rintro x z u v y r ⟨a,b,c⟩ ⟨e,f,g⟩ same
  have p := CherryPicker.totals b.truthful
  have q := CherryPicker.totals f.truthful
  have l := a.2.1.length_le
  have h := e.2.1.length_le
  have bound : distance x.length (fails z) u.length (fails v) ≤ 4 := by
    unfold distance fails
    unfold gaps at c g
    omega
  obtain ⟨len, count⟩ := residue_law _ _ _ _ bound (congrArg Fin.val same)
  change x.length = u.length at len
  change failures z = failures v at count
  constructor
  · rw [← ClosingTime.zero_iff a, ← ClosingTime.zero_iff e, ClosingTime.lost, ClosingTime.lost, len]
  · constructor
    · unfold Hidden
      rw [count]
    · rw [CherryPicker.by_failures b.truthful, CherryPicker.by_failures f.truthful, b.size, f.size, count]

def cell (i : Nat) : Nat × Nat :=
  [(3,2),(4,2),(2,0),(1,3),(2,3),(3,3),(1,1),(2,1),(3,1),(2,4),(0,2),(1,2),(2,2)][i]?.getD (0,0)

theorem cells : ∀ i : Fin 13,
    distance (cell i.val).1 (cell i.val).2 2 2 ≤ 2 ∧
    residue (cell i.val).1 (cell i.val).2 = i.val := by
  unfold distance residue
  decide

theorem shared_report {n i j : Nat} (hn : 5 ≤ n) (hi : i ≤ 4) (hj : j ≤ 4)
    (ij : i ≤ j) :
    ∃ r, Valid n 4 (stair n i) r ∧ Valid n 4 (stair n j) r ∧
      gaps r = j-i ∧ ((Hidden (stair n i) r ↔ Hidden (stair n j) r) → i=j) := by
  rcases Nat.eq_or_lt_of_le ij with eq|lt
  · subst j
    let x := stair n i
    have size : x.length = n := by
      simp [x, stair]; omega
    have legal (z : Batch) : Truth z (z.map some) := by
      induction z with
      | nil => exact .nil
      | cons b t ih => exact .keep b ih
    have gap : CherryPicker.gaps (x.map some) = 0 := by
      apply List.count_eq_zero_of_not_mem
      simp
    have live := (CherryPicker.totals (legal x)).1
    rw [gap, Nat.add_zero, size] at live
    have ok : Valid n 4 x (x.map some) :=
      ⟨size,legal x,by rw [live]; omega,by rw [gap]; decide⟩
    exact ⟨_,ok,ok,gap.trans (Nat.sub_self _).symm,fun _ => rfl⟩
  · obtain ⟨a,b,neg,pos,_⟩ :=
      CherryPicker.opposite (N:=n) (k:=4) lt (by omega) (by omega) (by omega)
    exact ⟨_,a,b,by simp [gaps, CherryPicker.gaps, shared, List.count_replicate],
      fun same => False.elim (neg (same.mpr pos))⟩

theorem lower_four {n m : Nat} (hn : 5 ≤ n) (h : SharedFour n m) : 13 ≤ m := by
  obtain ⟨tag,ok⟩ := h
  have separate (x j y k : Nat)
      (a : distance x j 2 2 ≤ 2) (b : distance y k 2 2 ≤ 2)
      (order : j ≤ k)
      (same : tag (List.range x) (stair n j) = tag (List.range y) (stair n k)) :
      x = y ∧ j = k := by
    unfold distance at a b
    obtain ⟨r,l,r',gap,sep⟩ := shared_report (i:=j) (j:=k) hn (by omega) (by omega) order
    let t := List.range (min x y)
    have left : within n (List.range x) (stair n j) t r :=
      ⟨⟨List.nodup_range, List.range_sublist.mpr (Nat.min_le_left _ _),
        by simp only [t, List.length_range]; omega⟩,l,by simp only [t, List.length_range, gap]; omega⟩
    have right : within n (List.range y) (stair n k) t r :=
      ⟨⟨List.nodup_range, List.range_sublist.mpr (Nat.min_le_right _ _),
        by simp only [t, List.length_range]; omega⟩,r',by simp only [t, List.length_range, gap]; omega⟩
    obtain ⟨agree,seen,_⟩ := ok _ _ _ _ _ _ left right same
    refine ⟨?_,sep seen⟩
    rcases Nat.le_total x y with le|le
    · have e := agree.mp (congrArg List.range (Nat.min_eq_left le).symm)
      simpa [t,Nat.min_eq_left le] using (congrArg List.length e).symm
    · have e := agree.mpr (congrArg List.range (Nat.min_eq_right le).symm)
      simpa [t,Nat.min_eq_right le] using congrArg List.length e
  let label (i : Fin 13) := tag (List.range (cell i.val).1) (stair n (cell i.val).2)
  have inj : Function.Injective label := by
    intro i j same
    have pair : cell i.val = cell j.val := by
      rcases Nat.le_total (cell i.val).2 (cell j.val).2 with ord|ord
      · obtain ⟨x,y⟩ := separate _ _ _ _ (cells i).1 (cells j).1 ord same
        exact Prod.ext x y
      · obtain ⟨x,y⟩ := separate _ _ _ _ (cells j).1 (cells i).1 ord same.symm
        exact (Prod.ext x y).symm
    apply Fin.ext
    have a := (cells i).2
    rw [pair] at a
    exact a.symm.trans (cells j).2
  have uniq : ((List.finRange _).map label).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange _).imp inj.ne)
  have sub : (List.finRange _).map label ⊆ List.finRange m := fun i _ => List.mem_finRange i
  simpa using uniq.length_le_of_subset sub

theorem shared_law : SharedLaw := by
  intro n m hn
  exact ⟨lower_four hn,sufficient_four n m⟩

end LastCrate
