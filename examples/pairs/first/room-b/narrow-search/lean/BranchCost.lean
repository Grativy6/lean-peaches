import PriceTag
open Window.Narrow Window.Warning Window.K
noncomputable section
set_option maxHeartbeats 3000000
set_option Elab.async false

namespace BranchCost

def eqN (a b : Nat) := a = b
def neN (a b : Nat) := a ≠ b
def ltN (a b : Nat) := a < b
def leN (a b : Nat) := a ≤ b
def eqB (a b : Bool) := a = b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def negP (a : Prop) := ¬a
def allN (f : Nat → Prop) := ∀ i, f i
def plusN (a b : Nat) := a+b
def timesN (a b : Nat) := a*b
def nextN (a : Nat) := a+1
def paint (k : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | d+1, n => if n < 2^d then paint k d n else
    xor (paint k d (n%2^d)) (openAt k d (n%2^d))
def color (k n : Nat) := paint k n n
def key (k n : Nat) : Tag := (if color k n then 1 else 0, (sample k n).2)
def small (k d : Nat) := request 1 (key k) d
def uses (k d n : Nat) := k<n ∧ ∃ j≤d, ∃ r∈active k j, n=r+2^j
def allSheets (P : (Nat → Tag) → Prop) := ∀ f,P f
def agrees (k d : Nat) (g : Nat → Tag) := ∀ i∈ledger k d, sample k i=g i
def knowsLow (k d : Nat) (g : Nat → Tag) := ∀ i∈ledger k d, (sample k i).1=(g i).1
def keepsFlags (k d : Nat) (g : Nat → Tag) := ∀ n, uses k d n → (g n).2=(sample k n).2
def getsKey (k d : Nat) (g : Nat → Tag) := ∀ i∈small k d,key k i=g i
def found (k d : Nat) (g : Nat → Tag) (n : Nat) := n∈Window.Narrow.read k g d
def oldCount (k d : Nat) := (ledger k d).length
def newCount (k d : Nat) := (small k d).length
def oldOnce (k d : Nat) := (ledger k d).Nodup
def newOnce (k d : Nat) := (small k d).Nodup
def inside (k d : Nat) := ∀ n ∈ small k d, n<2^(d+1)
def branches (k d : Nat) := (active k d).length
def variableAt (k d r : Nat) := Mixed k d r
def trail := zeros
def oddK (k : Nat) := Odd k
def warns (k n : Nat) := Extra n k
def final := finalDepth
def ceiling (d : Nat) := 2^(d+1)
def power (d : Nat) := (2:Nat)^d
def cube (k : Nat) := 2*k^3-k+1
def quad (k : Nat) := 2*(k*(2*k-2)+1)

def OddLaw : Prop :=
allN (fun k => implies (leN 3 k) (implies (oddK k)
  (both (oldOnce k (final k)) (both (leN (oldCount k (final k)) (cube k))
    (allSheets (fun f => implies (agrees k (final k) f)
      (allN (fun n => iffP (found k (final k) f n) (warns k n)))))))))

def WidthLaw : Prop :=
allN (fun k => allN (fun d => implies (ltN 0 k) (leN (branches k d) k)))

def FlagLaw : Prop :=
allN (fun k => allN (fun d => allSheets (fun f => implies (ltN 0 k)
  (implies (knowsLow k d f) (iffP
    (allN (fun n => iffP (found k d f n) (both (ltN n (ceiling d)) (warns k n))))
    (keepsFlags k d f))))))

def ColorLaw : Prop :=
allN (fun k => allN (fun d => allN (fun r => implies (ltN r (power d))
  (iffP (variableAt k d r) (negP (eqB (color k r) (color k (plusN r (power d)))))))))

def PriceLaw : Prop :=
allN (fun k => allN (fun d => implies (ltN 0 k)
  (both (newOnce k d) (both (inside k d)
    (eqN (timesN (nextN k) (newCount k d)) (timesN 2 (oldCount k d)))))))

def ReplayLaw : Prop :=
allN (fun k => allN (fun d => allSheets (fun f => implies (ltN 0 k)
  (implies (getsKey k d f) (allN (fun n => iffP (both (ltN k n) (found 1 d f n))
     (both (ltN n (ceiling d)) (warns k n))))))))

def QuadraticLaw : Prop :=
allN (fun k => implies (leN 3 k) (implies (oddK k)
  (both (leN (newCount k (final k)) (quad k))
    (allSheets (fun f => implies (getsKey k (final k) f)
      (allN (fun n => iffP (both (ltN k n) (found 1 (final k) f n)) (warns k n))))))))

def TrapLaw : Prop :=
both (eqN (trail 3 7) (trail 3 15))
  (both (neN (trail 3 7) (trail 3 23)) (negP (eqB (color 3 7) (color 3 15))))

private theorem stable (k n i j : Nat) (lo : n<2^i) (le : i≤j) :
    paint k j n=paint k i n := by
  induction j,le using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [paint,ite_eq_left (lo.trans_le (Nat.pow_le_pow_right (by decide) hj)),ih]

private theorem view {k n d : Nat} (lo : n<2^d) : color k n=paint k d n := by
  unfold color
  rcases le_total n d with L|L
  · exact (stable _ _ _ _ Nat.lt_two_pow_self L).symm
  · exact stable _ _ _ _ lo L

private theorem pair {k d r : Nat} (lt : r<2^d) :
    color k (r+2^d)=xor (color k r) (openAt k d r) := by
  rw [view (show r+2^d<2^(d+1) by rw [pow_succ];omega),
    paint,ite_eq_right (by omega),Nat.add_mod_right,Nat.mod_eq_of_lt lt,view lt]

private def ready (k b : Nat) (f : Nat → Tag) :=
  ∀ d r, r<2^d → keep b (strip b d r f)=openAt k d r

private theorem light (k : Nat) : ready k 1 (key k) := by
  intro d r h
  rw [keep]
  simp only [List.range_one,List.any_cons,List.any_nil,Bool.or_false,
    get_start _ _ _ _ (by decide : 0≤1),get_start _ _ _ _ (by decide : 0+1≤1),
    Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.zero_add]
  unfold key
  rw [pair h]
  cases color k r <;> cases openAt k d r <;> rfl

private theorem patch_ok (k : Nat) (f : Nat → Tag) :
    ready k k (fun i => ((sample k i).1,(f i).2)) := by
  intro d r _
  apply Bool.eq_iff_iff.mpr
  rw [open_iff]
  simp only [keep,List.any_eq_true,List.mem_range,bne_iff_ne]
  rw [get_start _ _ _ _ (Nat.zero_le _),Nat.mul_zero,Nat.add_zero]
  exact ⟨fun ⟨i,l,e⟩ => ⟨i,l,by rw [get_start _ _ _ _ l] at e;exact e⟩,
    fun ⟨i,l,e⟩ => ⟨i,l,by rw [get_start _ _ _ _ l];exact e⟩⟩

private def paintStrip (p d : Nat) (f : Nat → Tag) (r : Nat) := strip p d r f
private theorem active_run {k p : Nat} {f : Nat → Tag} (hk : 0<k)
    (T : ready k p f) (d : Nat) :
    (run p f d).here=(active k d).map (paintStrip p d f) := by
  induction d with
  | zero => simp [run,active,paintStrip,strip]
  | succ d ih =>
    have split : splitCache p d f ((active k d).map (paintStrip p d f)) =
        (splitAt d (active k d)).map (paintStrip p (d+1) f) := by
      simp only [splitCache,paintStrip,List.map_map,Function.comp_def,expand_exact,splitAt,List.map_append]
      rfl
    rw [run,Window.Narrow.next]
    dsimp only
    rw [ih,split,List.filter_map,active]
    congr 1
    apply List.filter_congr
    intro x X
    exact T _ _ (((split_iff (fun _ h => active_lt hk h) _).mp X).1)

private theorem band_request {k p : Nat} {f : Nat → Tag} (hk : 0<k)
    (T : ready k p f) (d : Nat) :
    request p f (d+1)=request p f d ++ (active k d).flatMap (added p d) := by
  rw [request,active_run hk T]
  rw [batch,List.flatMap_map]
  rfl

private theorem paid_structure {k p d : Nat} {f : Nat → Tag} (hk : 0<k)
    (T : ready k p f) : (request p f d).Nodup ∧
    (∀ n ∈ request p f d, n<2^d*(p+1)) ∧
    (request p f d).length=(p+1)*(work k d+1) := by
  induction d with
  | zero =>
    rw [request,work]
    exact ⟨List.nodup_range,by simp⟩
  | succ d ih =>
    obtain ⟨once,hi,len⟩ := ih
    have nodup : ((active k d).flatMap (added p d)).Nodup := by
      rw [List.nodup_flatMap]
      constructor
      · intro r _
        exact List.nodup_range.map (fun _ _ eq => Nat.add_left_cancel
          (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos d) (Nat.add_left_cancel eq)))
      · apply List.Pairwise.imp_of_mem _ (distinct hk d)
        intro r q hr hq ne x a b
        exact ne ((within (active_lt hk hr) a).2.2.symm.trans
          (within (active_lt hk hq) b).2.2)
    have area (n : Nat) (mem : n ∈ (active k d).flatMap (added p d)) :
        2^d*(p+1)≤n ∧ n<2^(d+1)*(p+1) := by
      obtain ⟨r,R,N⟩ := List.mem_flatMap.mp mem
      exact ⟨(within (active_lt hk R) N).1,(within (active_lt hk R) N).2.1⟩
    rw [band_request hk T,List.nodup_append]
    refine ⟨⟨once,nodup,?_⟩,?_,?_⟩
    · intro n hn m hm
      exact ((hi n hn).trans_le (area m hm).1).ne
    · intro n N
      rcases List.mem_append.mp N with I | I
      · exact (hi n I).trans_le (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))
      · exact (area n I).2
    · have card (xs : List Nat) : (xs.flatMap (added p d)).length=(p+1)*xs.length := by
        induction xs with
        | nil => simp
        | cons r rs g =>
          rw [List.flatMap_cons,List.length_append,g,List.length_cons,Nat.mul_succ]
          simp [added,Nat.add_comm]
      rw [List.length_append,card,len,work]
      ring

private theorem mark {k p : Nat} {f : Nat → Tag} (hk : 0<k)
    (hp : 0<p) (T : ready k p f) (d n : Nat) :
    n∈report p d (run p f d).here ↔
      (∃ r∈active k d, n=r+2^d) ∧ p<n ∧ (f n).2=true := by
  rw [active_run hk T,report,List.mem_map]
  have U (r : Nat) : ringAt p d (paintStrip p d f r)=true ↔
      p<r+2^d ∧ (f (r+2^d)).2=true := by
    rw [paintStrip,ringAt,Bool.and_eq_true,decide_eq_true_eq,
        get_start _ _ _ _ (show 1≤p by omega),Nat.mul_one]
    rfl
  constructor
  · rintro ⟨c,C,rfl⟩
    obtain ⟨I,E⟩ := List.mem_filter.mp C
    obtain ⟨r,R,rfl⟩ := List.mem_map.mp I
    exact ⟨⟨r,R,rfl⟩,(U r).mp E⟩
  · rintro ⟨⟨r,R,rfl⟩,E⟩
    exact ⟨_,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨r,R,rfl⟩,(U r).mpr E⟩,rfl⟩

private theorem listed {k p : Nat} {f : Nat → Tag} (hk : 0<k)
    (hp : 0<p) (T : ready k p f) (d n : Nat) :
    n∈read p f d ↔
      (∃ j≤d, ∃ r∈active k j, n=r+2^j) ∧ p<n ∧ (f n).2=true := by
  induction d with
  | zero =>
    change n∈report p 0 (run p f 0).here ↔ _
    rw [mark hk hp T]
    simp
  | succ d ih =>
    change n∈read p f d ++ report p (d+1) (run p f (d+1)).here ↔ _
    rw [List.mem_append,ih,mark hk hp T]
    constructor
    · rintro (⟨⟨j,J,A⟩,H⟩|⟨B,H⟩)
      · exact ⟨⟨j,by omega,A⟩,H⟩
      · exact ⟨⟨_,le_rfl,B⟩,H⟩
    · rintro ⟨⟨j,J,A⟩,H⟩
      rcases J.eq_or_lt with E|L
      · subst j
        exact .inr ⟨A,H⟩
      · exact .inl ⟨⟨j,by omega,A⟩,H⟩

private theorem ordinary (k : Nat) : ready k k (sample k) :=
  fun d r _ => keep_exact k d r

private theorem signal {k : Nat} (hk : 0<k) (d n : Nat) :
    n<2^(d+1) ∧ Extra n k ↔ uses k d n ∧ (sample k n).2=true := by
  rw [←solve_iff hk,solve,listed hk hk (ordinary k)]
  unfold uses
  exact ⟨fun ⟨A,B,C⟩ => ⟨⟨B,A⟩,C⟩,fun ⟨⟨B,A⟩,C⟩ => ⟨A,B,C⟩⟩

private theorem same_requests {k p : Nat} {f g : Nat → Tag} (hk : 0<k)
    (T : ready k p f) (U : ready k p g) (d : Nat) :
    request p f d=request p g d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [band_request hk T,band_request hk U,ih]

private theorem replace_flags {k : Nat} (hk : 0<k) (d : Nat) (f : Nat → Tag)
    (same : ∀ i∈ledger k d, (sample k i).1=(f i).1) (n : Nat) :
    n∈read k f d ↔ uses k d n ∧ (f n).2=true := by
  let g : Nat → Tag := fun i => ((sample k i).1,(f i).2)
  have G : ready k k g := patch_ok _ _
  have E : ∀ i ∈ request k g d, g i=f i := by
    rw [same_requests hk G (ordinary k)]
    intro i I
    exact Prod.ext (same i I) rfl
  rw [read_same (f:=g) E,listed hk hk G]
  unfold uses
  change (_ ∧ k<n ∧ (f n).2=true) ↔ _
  exact ⟨fun ⟨A,B,C⟩ => ⟨⟨B,A⟩,C⟩,fun ⟨⟨B,A⟩,C⟩ => ⟨A,B,C⟩⟩

private theorem color_read {k : Nat} (hk : 0<k) (d n : Nat) :
    (k<n ∧ n∈read 1 (key k) d) ↔ n<2^(d+1) ∧ Extra n k := by
  rw [listed hk (by decide : 0<1) (light k),signal hk]
  simp only [key,uses]
  constructor
  · rintro ⟨L,C,_,F⟩
    exact ⟨⟨L,C⟩,F⟩
  · rintro ⟨⟨L,C⟩,F⟩
    exact ⟨L,C,by omega,F⟩

theorem odd_law : OddLaw := by
  intro k L O
  exact Window.Narrow.odd_contract L O

theorem width_law : WidthLaw := by
  intro k d K
  exact (Window.Narrow.narrow K d).trans (min_le_left _ _)

theorem flag_law : FlagLaw := by
  intro k d f K T
  change 0<k at K
  change (∀ n, n∈read k f d ↔ n<2^(d+1) ∧ Extra n k) ↔ _
  simp only [replace_flags K d f T,signal K]
  constructor
  · intro H n M
    exact Bool.eq_iff_iff.mpr (by simpa only [and_iff_right M] using H n)
  · intro F n
    exact and_congr_right fun h => by rw [show (f n).2=(sample k n).2 from F n h]

theorem color_law : ColorLaw := by
  intro k d r L
  change r<2^d at L
  change Mixed k d r ↔ color k r≠color k (r+2^d)
  rw [←Window.Narrow.test_exact L,pair L]
  cases color k r <;> cases openAt k d r <;> decide

theorem price_law : PriceLaw := by
  intro k d K
  obtain ⟨unique,bound,cost⟩ := paid_structure (d:=d) K (light k)
  refine ⟨unique,?_,?_⟩
  · intro n N
    have H := bound n N
    change n<2^(d+1)
    rw [pow_succ]
    exact H
  · unfold eqN timesN nextN newCount small oldCount
    rw [cost,exact_queries]
    ring

theorem replay_law : ReplayLaw := by
  intro k d f K H n
  change k<n ∧ n∈read 1 f d ↔ _
  rw [Window.Narrow.read_same (f:=key k) (d:=d) H]
  exact color_read K _ _

theorem quadratic_law : QuadraticLaw := by
  intro k L O
  change 3≤k at L
  have K : 0<k := by omega
  constructor
  · unfold leN newCount small final quad
    rw [(paid_structure K (light k)).2.2]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (work_bound K _) _)
  · intro f F n
    exact (replay_law k (final k) f K F n).trans
      (and_iff_right_of_imp fun h => by
        have H := Window.Block.band_bits n k L O h
        change n < 2^(2*k-2+1)
        rwa [show 2*k-2+1=2*k-1 by omega])

theorem trap_law : TrapLaw := by
  have B : trail 3 7≠trail 3 23 := by unfold trail;decide +kernel
  refine ⟨by unfold eqN trail;decide +kernel,B,?_⟩
  exact (color_law 3 3 7 (by unfold ltN power;decide)).mp
    ⟨7,23,rfl,rfl,by decide +kernel⟩

end BranchCost
