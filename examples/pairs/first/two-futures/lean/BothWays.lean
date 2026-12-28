import Sixteen
import OneQuiet

/-! Room A. Name two attaining hidden allocations, then test which
    histories still support both suffixes in both allocations. -/
noncomputable section
namespace BothWays
open GapWord Masks Pairing Menu Quota Plan Finset Pattern Hidden Earned Packets Totals
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def everyW (p : Rates → Prop) := ∀ w, p w
def someW (p : Rates → Prop) := ∃ w, p w
def allD (p : Nat → Prop) := ∀ d, p d
def askD (p : Nat → Prop) := ∃ d, p d
def everyMode (p : Bool → Prop) := ∀ b, p b
def both (p q : Prop) := p ∧ q
def given (p q : Prop) := p → q
def iffP (p q : Prop) := p ↔ q
def free := false
def capped := true
def minimum (w : Rates) (D : Nat) := RoomB.minimum w 16 D
def clock (w : Rates) (D : Nat) := OneQuiet.best 16 w 18 D
def budget (D : Nat) := D = 2^18+1
def leastPairs (w : Rates) (D : Nat) (b : Bool) (n : Nat) :=
  IsLeast (Sharp.outcomes w 16 D b) n
def permitted (w : Rates) (D : Nat) (b : Bool) (μ : Tree) :=
  keeps μ w 16 D ∧ (b=true → tagged μ 16 D)
def extremes (p : Word) := changes p=0 ∨ changes p=16
def mustKeep (w : Rates) (D : Nat) (b : Bool) :=
  ∀ μ, permitted w D b μ → ∀ p : Word, p.length=16 → extremes p → TruePair.history μ p 3
def separate (w : Rates) (D : Nat) (b : Bool) (n : Nat) :=
  ∃ μ ν, permitted w D b μ ∧ permitted w D b ν ∧
    Survivors.count μ 16=n ∧ Survivors.count ν 16=n ∧
    ∀ p : Word, p.length=16 →
      (TruePair.history μ p 3 ∧ TruePair.history ν p 3 ↔ extremes p)
def rowSize (b : Bool) (f : Nat) := Survivors.row b 16 f
def rowAt (b : Bool) (f m : Nat) := rowSize b f = m
def topFree := 42
def topCap := 23376
def eligibleF (f : Nat) := f ≤ 16
def shape (f : Nat) :=
  (∑ r∈range 17, (fibre 16 r f).card) = (byCount 16 f).card ∧
  (byCount 16 f).card = Nat.choose 16 f ∧
  ∀ r, r ≤ 16 → (fibre 16 r f).card = Pattern.ways r f
def named (w : Rates) (D : Nat) (b : Bool) :=
  ∀ p : Word, p.length=16 →
    ((∀ μ, permitted w D b μ → TruePair.history μ p 3) ↔ extremes p)
def shared (μ ν : Tree) :=
  #((words 16).filter fun p => TruePair.history μ p 3 ∧ TruePair.history ν p 3)
def leastCommon (w : Rates) (D : Nat) (b : Bool) (n k : Nat) :=
  (∀ μ ν, permitted w D b μ → permitted w D b ν → k ≤ shared μ ν) ∧
  ∃ μ ν, permitted w D b μ ∧ permitted w D b ν ∧
    Survivors.count μ 16=n ∧ Survivors.count ν 16=n ∧ shared μ ν=k

def ExistsLaw : Prop :=
  someW (fun w => askD (fun D => minimum w D))

def ClockLaw : Prop :=
  everyW (fun w => allD (fun D => iffP (minimum w D) (clock w D)))

def PriceLaw : Prop :=
  everyW (fun w => allD (fun D => given (minimum w D) (budget D)))

def ExactLaw : Prop :=
  everyW (fun w => allD (fun D => given (minimum w D)
    (both (leastPairs w D free topFree) (leastPairs w D capped topCap))))

def ExtremeLaw : Prop :=
  everyW (fun w => allD (fun D => given (minimum w D)
    (everyMode (fun b => mustKeep w D b))))

def SwapLaw : Prop :=
  everyW (fun w => allD (fun D => given (minimum w D)
    (both (separate w D free topFree) (separate w D capped topCap))))

def EightLaw : Prop :=
  both (rowAt free 8 1) (rowAt capped 8 3218)

def ShapeLaw : Prop :=
  allD (fun f => given (eligibleF f) (shape f))

def NamedLaw : Prop :=
  everyW (fun w => allD (fun D => given (minimum w D)
    (both (named w D free) (named w D capped))))

def OverlapLaw : Prop :=
  everyW (fun w => allD (fun D => given (minimum w D)
    (both (leastCommon w D free topFree 2) (leastCommon w D capped topCap 2))))

theorem exists_law : ExistsLaw := by
  exact RoomB.exists_minimum 16

theorem clock_law : ClockLaw := by
  intro w D
  have q : RoomB.minimum w 16 D ↔
      TwoEnds.present w 18 D ∧ D=TwoEnds.capacity 18 := by
    rw [RoomB.bridge]
    constructor
    · intro a
      exact ⟨Report.bridge.mp a.1, Earned.exact_cost a⟩
    · rintro ⟨p,e⟩
      refine ⟨Report.bridge.mpr p,fun v E r => ?_⟩
      rw [e]
      exact Earned.lower r
  have C : clock w D ↔ First.first 16 19 ∧ TwoEnds.present w 18 D ∧ D=TwoEnds.capacity 18 :=
    OneQuiet.optimum_law 16 w 18 D
  exact q.trans ((and_iff_right First.nineteen).symm.trans C.symm)

theorem price_law : PriceLaw := by
  intro w D p
  exact (RoomB.result p).1

theorem exact_law : ExactLaw := by
  intro w D p
  exact Sixteen.exact p

theorem extreme_law : ExtremeLaw := by
  intro w D m b μ u p l e
  apply TruePair.required (w:=w) (D:=D) _ u.1.shown
  · apply (Ends.extreme p).mpr
    rw [l]
    exact e
  rw [l]
  exact RoomB.bridge.mp m

theorem eight_law : EightLaw := by
  unfold EightLaw both rowAt rowSize free capped
  decide +kernel

variable {b : Bool} {S T : Finset Word}

theorem missed {x : Word → ℝ} (a : Menu.Fits b S x) :
    #(S.filter fun p => x p=0) = limit b S.card := by
  rw [card_filter]
  exact a.missing

theorem disjoint_left (b : Bool) (S : Finset Word) :
    ∃ x x' : Word → ℝ, Menu.Fits b S x ∧ Menu.Fits b S x' ∧
      ∀ p∈S, x' p=0 → x p≠0 := by
  have half := Menu.small b S.card
  obtain ⟨x,hx,_⟩ := Menu.pick (b:=b) (Subset.refl S) (by omega)
  have h := card_filter_add_card_filter_not (s:=S) (fun p => x p=0)
  rw [missed hx] at h
  have enough : limit b S.card ≤ #(S.filter fun p => x p≠0) := by
    change _ ≤ #(S.filter fun p => ¬x p=0)
    omega
  obtain ⟨x',hx',sub⟩ := Menu.pick (filter_subset _ _) enough
  exact ⟨x,x',hx,hx',fun p hp eq => (mem_filter.mp (sub p hp eq)).2⟩

theorem exact_zeros (sub : T ⊆ S) (size : T.card=limit b S.card) :
    ∃ y, Menu.Fits b S y ∧ ∀ p∈S, y p=0 ↔ p∈T := by
  obtain ⟨y,h,part⟩ := Menu.pick sub size.ge
  have le : (S.filter fun p => y p=0) ⊆ T := by
    intro p hp
    exact part p (mem_filter.mp hp).1 (mem_filter.mp hp).2
  have eq := eq_of_subset_of_card_le le (size.trans (missed h).symm).le
  refine ⟨y,h,fun p hp => ?_⟩
  rw [← eq,mem_filter,and_iff_right hp]

theorem disjoint_right {x x' : Word → ℝ}
    (apart : ∀ p∈S, x' p=0 → x p≠0)
    (enough : limit b S.card ≤ #(S.filter fun p => x p≠0))
    (enough' : limit b S.card ≤ #(S.filter fun p => x' p≠0)) :
    ∃ y y', Menu.Fits b S y ∧ Menu.Fits b S y' ∧
      (∀ p∈S, y p=0 → x p≠0) ∧ (∀ p∈S, y' p=0 → x' p≠0) ∧
      (Even S.card → ∀ p∈S, y p=0 ∨ y' p=0) := by
  by_cases ev : Even S.card
  · have half : 2*limit b S.card = S.card := by
      have m := Nat.even_iff.mp ev
      simp [limit,m]
      omega
    have sub : (S.filter fun p => x' p=0) ⊆ (S.filter fun p => x p≠0) := by
      intro p hp
      obtain ⟨u,v⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨u,apart p u v⟩
    have le : #(S.filter fun p => x' p=0) ≤ limit b S.card := by
      have := card_filter_add_card_filter_not (s:=S) (fun p => x' p=0)
      change _ ≤ #(S.filter fun p => ¬x' p=0) at enough'
      omega
    obtain ⟨A,lo,hi,num⟩ := exists_subsuperset_card_eq sub le enough
    have incl : A ⊆ S := hi.trans (filter_subset _ _)
    have num' : (S\A).card=limit b S.card := by
      rw [card_sdiff_of_subset incl]
      omega
    obtain ⟨y,h,g⟩ := exact_zeros incl num
    obtain ⟨y',h',g'⟩ := exact_zeros (sdiff_subset (s:=S) (t:=A)) num'
    refine ⟨y,y',h,h',fun p hp z => ?_,fun p hp z q => ?_,fun _ p hp => ?_⟩
    · exact (mem_filter.mp (hi ((g p hp).mp z))).2
    · exact (mem_sdiff.mp ((g' p hp).mp z)).2 (lo (mem_filter.mpr ⟨hp,q⟩))
    · rw [g p hp,g' p hp,mem_sdiff,and_iff_right hp]
      exact Classical.em _
  · obtain ⟨y,h,g⟩ := Menu.pick (filter_subset _ _) enough
    obtain ⟨y',h',g'⟩ := Menu.pick (filter_subset _ _) enough'
    exact ⟨y,y',h,h',fun p hp z => (mem_filter.mp (g p hp z)).2,
      fun p hp z => (mem_filter.mp (g' p hp z)).2,fun e => (ev e).elim⟩

theorem pair_plan (b : Bool) (N : Nat) :
    ∃ x y x' y', FitsBoth b N x y ∧ FitsBoth b N x' y' ∧
      ∀ p : Word, p.length=N → Even (N.choose (changes p)) → y p=0 ∨ y' p=0 := by
  choose left left' ok ok' apart using fun r f => disjoint_left b (fibre N r f)
  let x (p : Word) := left (GapWord.last p) (changes p) p
  let x' (p : Word) := left' (GapWord.last p) (changes p) p
  have l (r f : Nat) : Menu.Fits b (fibre N r f) x := by
    apply Menu.copy (ok r f)
    intro p h
    obtain ⟨_,a,c⟩ := (member _ _ _ _).mp h
    simp [x,a,c]
  have l' (r f : Nat) : Menu.Fits b (fibre N r f) x' := by
    apply Menu.copy (ok' r f)
    intro p h
    obtain ⟨_,a,c⟩ := (member _ _ _ _).mp h
    simp [x',a,c]
  have dis (f : Nat) : ∀ p∈byCount N f, x' p=0 → x p≠0 := by
    intro p h
    exact apart _ _ p ((member _ _ _ _).mpr ⟨((by_count _ _ _).mp h).1,rfl,rfl⟩)
  choose right right' good good' sep sep' cover using fun f =>
    disjoint_right (dis f) (Plan.enough l f) (Plan.enough l' f)
  let y (p : Word) := right (changes p) p
  let y' (p : Word) := right' (changes p) p
  refine ⟨x,y,x',y',⟨l,fun f => ?_,?_⟩,⟨l',fun f => ?_,?_⟩,?_⟩
  · apply Menu.copy (good f)
    intro p h
    simp [y,((by_count _ _ _).mp h).2]
  · intro p h
    exact sep (changes p) p ((by_count _ _ _).mpr ⟨h,rfl⟩)
  · apply Menu.copy (good' f)
    intro p h
    simp [y',((by_count _ _ _).mp h).2]
  · intro p h
    exact sep' (changes p) p ((by_count _ _ _).mpr ⟨h,rfl⟩)
  · intro p h e
    rw [← total_count] at e
    exact cover (changes p) e p ((by_count _ _ _).mpr ⟨h,rfl⟩)

theorem attain {w D N} {x y : Word → ℝ} (a : optimal w 0 N D) (g : FitsBoth b N x y) :
    ∃ μ, keeps μ w N D ∧ (b=true → tagged μ N D) ∧
      Survivors.count μ N = Survivors.minimum b N ∧
      ∀ p : Word, p.length=N → y p=0 → ¬TruePair.history μ p 3 := by
  obtain ⟨μ,k,t,arms⟩ := Allocation.realized a g
  refine ⟨μ,k,t,?_,?_⟩
  · have map : ∀ p ∈ words N, changes p ∈ range (N+1) := by
      intro p e
      have l := (count_le p).trans (in_range p)
      exact mem_range.mpr (Nat.lt_succ_of_le (l.trans_eq ((membership p N).mp e)))
    rw [Survivors.count, ← sum_fiberwise_of_maps_to map]
    exact sum_congr rfl (fun f _ => Sharp.at_row a k.shown g arms f)
  · intro p l z kept
    have pos := ((Together.on_both a k.shown p l).mp kept).2
    exact (mul_pos (Packets.price a) pos).ne' ((arms p l).2.trans z)

theorem middle_even {f : Nat} (p : 0<f) (u : f<16) : Even (Nat.choose 16 f) := by
  have E : ∀ i : Fin 16, i.val≠0 → (Nat.choose 16 i.val)%2=0 := by decide +kernel
  exact Nat.even_iff.mpr (E ⟨f,u⟩ p.ne')

theorem two_tables {w D} (m : minimum w D) (b : Bool) :
    separate w D b (Survivors.minimum b 16) := by
  have a := RoomB.bridge.mp m
  obtain ⟨x,y,x',y',g,g',cover⟩ := pair_plan b 16
  obtain ⟨μ,k,t,c,kill⟩ := attain a g
  obtain ⟨ν,k',t',c',kill'⟩ := attain a g'
  refine ⟨μ,ν,⟨k,t⟩,⟨k',t'⟩,c,c',fun p l => ?_⟩
  constructor
  · rintro ⟨u,v⟩
    by_contra n
    have le := (count_le p).trans (in_range p)
    unfold extremes at n
    rcases cover p l (middle_even (by omega) (by omega)) with z|z
    · exact kill p l z u
    · exact kill' p l z v
  · intro e
    exact ⟨extreme_law w D m b μ ⟨k,t⟩ p l e,extreme_law w D m b ν ⟨k',t'⟩ p l e⟩

theorem swap_law : SwapLaw := by
  intro w D m
  have a := two_tables m false
  have c := two_tables m true
  rw [Sixteen.numbers.1] at a
  rw [Sixteen.numbers.2] at c
  exact ⟨a,c⟩

/- The two-arm reduction. The Rocq model groups slots by change count
and then old last date. This proof works directly on the corresponding
word sets and shows both directions without an optimal-omissions premise.
The lifting argument uses the original Allocation.schedule construction. -/

def cell (b : Bool) (S : Finset Word) (z : Word → ℝ) :=
  Pairing.valid S z ∧ (b=true → Pairing.bit S z)
def board (b : Bool) (N : Nat) (x y : Word → ℝ) :=
  (∀ r f, r ≤ N → cell b (fibre N r f) x) ∧
  ∀ f, cell b (byCount N f) y

variable {N D : Nat} {w : Rates} {μ : Tree} {x y : Word → ℝ}

theorem to_layer (g : board b N x y) (v : Word) (l : v.length=N+1) :
    cell b (Bundle.group v) (Allocation.schedule x y) := by
  cases v with
  | nil => simp at l
  | cons d p =>
    simp only [List.length_cons,Nat.succ.injEq] at l
    cases d
    · have r := (in_range p).trans_eq l
      have c := g.1 _ (changes p) r
      rw [Bundle.group,List.length_cons,l,GapWord.last,changes,holding _ _ _ r]
      refine ⟨⟨?_,?_⟩,?_⟩
      · intro z hz
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
        rcases c.1.1 u hu with h|h|h <;> rw [Allocation.schedule,h] <;> norm_num
      · rw [sum_image (Masks.injective false).injOn,card_image_of_injective _ (Masks.injective false)]
        simp only [Allocation.schedule,sum_sub_distrib,sum_const,nsmul_eq_mul,c.1.2]
        ring
      intro cap
      obtain ⟨i,j,tag⟩ := c.2 cap
      refine ⟨2-i,2-j,fun z hz => ?_⟩
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
      rcases tag u hu with e|e <;> simp [Allocation.schedule,e]
    · have c := g.2 (changes p)
      rw [Bundle.group,List.length_cons,GapWord.last,changes,l,moving]
      refine ⟨⟨?_,?_⟩,?_⟩
      · intro z hz
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
        exact c.1.1 _ hu
      · rw [sum_image (Masks.injective true).injOn,card_image_of_injective _ (Masks.injective true)]
        exact c.1.2
      intro cap
      obtain ⟨i,j,tag⟩ := c.2 cap
      refine ⟨i,j,fun z hz => ?_⟩
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
      exact tag _ hu

theorem lift_board (a : optimal w 0 N D) (g : board b N x y) :
    ∃ μ, keeps μ w N D ∧ (b=true → tagged μ N D) ∧
      ∀ p : Word, p.length=N → (D:ℝ)*hc μ p=x p ∧ (D:ℝ)*ch μ p=y p := by
  have h : Layer.balanced (N+1) (Allocation.schedule x y) := fun v l => (to_layer g v l).1
  refine ⟨_,LiftPlan.keeps_all a h,fun c => LiftPlan.tagged_all a h
    (fun v l => (to_layer g v l).2 c),fun p l => ?_⟩
  constructor
  · unfold hc
    rw [LiftPlan.new a h (by simp [l]),Allocation.schedule]
    ring
  exact LiftPlan.old a h (u:=true::p) (by simp [l]) (by simp [GapWord.last])

theorem values_hc (a : optimal w 0 N D) (k : keeps μ w N D)
    (p : Word) (l : p.length=N) :
    (D:ℝ)*hc μ p = if GapWord.last p=0 then 1 else 2 - Packets.held μ D (false::p) := by
  by_cases e : GapWord.last p=0
  · rw [ite_eq_left e]
    have q : changes p=0 := by have := count_le p;omega
    have one : Pattern.ways (GapWord.last (false::p)) (changes (false::p))=1 := by
      rw [GapWord.last,changes,q,e];rfl
    rw [hc,Hidden.unique_children k.shown a.1.1 (false::p) one true,weight,
      List.length_cons,List.length_cons,GapWord.last,List.length_cons,l]
    exact Together.paid a
  rw [ite_eq_right e]
  have two := Packets.two a k (z:=false::p) (by simp [l]) (by simp [GapWord.last];omega)
  rw [k.shown.fork,mul_add] at two
  unfold hc Packets.held
  linarith

theorem left_cell (a : optimal w 0 N D) (k : keeps μ w N D) (t : b=true → tagged μ N D)
    (r f : Nat) (l : r≤N) :
    cell b (fibre N r f) (fun p => (D:ℝ)*hc μ p) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p h
    obtain ⟨len,rp,_⟩ := (Masks.member _ _ _ _).mp h
    dsimp only
    rw [values_hc a k p len]
    by_cases low : GapWord.last p=0
    · simp [low]
    rw [ite_eq_right low]
    have c := Packets.count a k (z:=false::p) (by simp [len]) (by simp [GapWord.last];omega)
    rcases c with z|z|z <;> rw [z] <;> norm_num
  · rw [← mul_sum,hc_cell k.shown a.1.1 r f l,mul_sum]
    simp [Together.paid a]
  intro cap
  by_cases empty : (fibre N r f).Nonempty
  · obtain ⟨v,hv⟩ := empty
    obtain ⟨len,rl,fl⟩ := (Masks.member _ _ _ _).mp hv
    obtain ⟨i,j,tags⟩ := t cap (false::v) (by simp [len])
    rw [Bundle.group,List.length_cons,GapWord.last,changes,len,rl,fl,holding _ _ _ l] at tags
    refine ⟨if r=0 then 1 else 2-i, if r=0 then 1 else 2-j,fun p hp => ?_⟩
    obtain ⟨lp,rp,_⟩ := (Masks.member _ _ _ _).mp hp
    dsimp only
    rw [values_hc a k p lp,rp]
    rcases tags _ (mem_image_of_mem _ hp) with z|z
    · left; rw [z]
    · right; rw [z]
  · exact ⟨0,0,fun p hp => (empty ⟨p,hp⟩).elim⟩

theorem right_cell (a : optimal w 0 N D) (k : keeps μ w N D) (t : b=true → tagged μ N D)
    (f : Nat) : cell b (byCount N f) (fun p => (D:ℝ)*ch μ p) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p h
    obtain ⟨len,_⟩ := (by_count _ _ _).mp h
    exact Packets.count a k (z:=true::p) (by simp [len]) (by simp [GapWord.last])
  · rw [← mul_sum,ch_total k.shown a,mul_sum]
    simp [Together.paid a]
  intro cap
  by_cases empty : (byCount N f).Nonempty
  · obtain ⟨p,hp⟩ := empty
    obtain ⟨lp,fp⟩ := (by_count _ _ _).mp hp
    obtain ⟨i,j,tags⟩ := t cap (true::p) (by simp [lp])
    rw [Bundle.group,List.length_cons,GapWord.last,changes,lp,fp,moving] at tags
    exact ⟨i,j,fun u hu => tags _ (mem_image_of_mem _ hu)⟩
  · exact ⟨0,0,fun p hp => (empty ⟨p,hp⟩).elim⟩

theorem transfer {x z : Word → ℝ} (c : cell b S x) (e : ∀ p ∈ S, z p=x p) :
    cell b S z := by
  refine ⟨⟨fun p hp => ?_,(sum_congr rfl e).trans c.1.2⟩,?_⟩
  · rw [e p hp]
    exact c.1.1 p hp
  intro t
  obtain ⟨i,j,tag⟩ := c.2 t
  exact ⟨i,j,fun p hp => by rw [e p hp]; exact tag p hp⟩

/-- Exact projection, for arbitrary whole assignments of both arms.
No optimality, non-overlap or saturation is required of the assignment. -/
theorem board_iff (m : RoomB.minimum w N D) :
    board b N x y ↔ ∃ μ, keeps μ w N D ∧ (b=true → tagged μ N D) ∧
      ∀ p : Word, p.length=N → (D:ℝ)*hc μ p=x p ∧ (D:ℝ)*ch μ p=y p := by
  have a := RoomB.bridge.mp m
  refine ⟨lift_board a,?_⟩
  rintro ⟨μ,k,t,arms⟩
  constructor
  · intro r f l
    apply transfer (left_cell a k t r f l)
    intro p h
    exact (arms p ((Masks.member _ _ _ _).mp h).1).1.symm
  · intro f
    apply transfer (right_cell a k t f)
    intro p h
    exact (arms p ((by_count _ _ _).mp h).1).2.symm

theorem read_slot (m : RoomB.minimum w N D) (k : keeps μ w N D)
    {p : Word} (l : p.length=N)
    (u : (D:ℝ)*hc μ p=x p) (v : (D:ℝ)*ch μ p=y p) :
    TruePair.history μ p 3 ↔ x p≠0 ∧ y p≠0 := by
  have a := RoomB.bridge.mp m
  rw [Together.on_both a k.shown p l, ← u, ← v,mul_ne_zero_iff,mul_ne_zero_iff,
    and_iff_right (Packets.price a).ne', and_iff_right (Packets.price a).ne']
  exact and_congr (lt_iff_le_and_ne.trans (by simp [hc,k.shown.nonneg,ne_comm]))
    (lt_iff_le_and_ne.trans (by simp [ch,k.shown.nonneg,ne_comm]))

theorem shape_law : ShapeLaw := by
  intro f _
  have shapeF (r : Nat) (l : r≤16) := Masks.number 16 r f l
  refine ⟨?_,Masks.total_count _ _,shapeF⟩
  rw [Masks.total_count,← Pattern.columns]
  exact sum_congr rfl (fun r h => shapeF r (Nat.le_of_lt_succ (mem_range.mp h)))

theorem forced_names {w D k} (m : minimum w D) (s : separate w D b k) : named w D b := by
  intro p len
  constructor
  · intro retained
    obtain ⟨μ,ν,h,h',_,_,eq⟩ := s
    exact (eq p len).mp ⟨retained μ h,retained ν h'⟩
  · exact fun e μ h => extreme_law w D m b μ h p len e

theorem named_law : NamedLaw := by
  intro w D m
  obtain ⟨x,y⟩ := swap_law w D m
  exact ⟨forced_names m x,forced_names m y⟩

def anchors := (words 16).filter extremes

theorem anchor_count : anchors.card = 2 := by
  have e : anchors = byCount 16 0 ∪ byCount 16 16 := by
    ext p
    simp only [anchors,mem_filter,membership,extremes,mem_union,by_count]
    tauto
  have d : Disjoint (byCount 16 0) (byCount 16 16) := by
    rw [Finset.disjoint_left]
    intro p a b
    have x := ((by_count _ _ _).mp a).2
    have y := ((by_count _ _ _).mp b).2
    omega
  rw [e,card_union_of_disjoint d,total_count,total_count]
  norm_num

theorem common_cost {w D k} (m : minimum w D) (s : separate w D b k) :
    leastCommon w D b k 2 := by
  constructor
  · intro μ ν a c
    rw [← anchor_count]
    apply card_le_card
    intro p h
    obtain ⟨u,e⟩ := mem_filter.mp h
    have l := (membership _ _).mp u
    exact mem_filter.mpr ⟨u,extreme_law w D m b μ a p l e, extreme_law w D m b ν c p l e⟩
  · obtain ⟨μ,ν,a,c,ma,mc,pair⟩ := s
    refine ⟨μ,ν,a,c,ma,mc,?_⟩
    rw [shared,← anchor_count,anchors]
    apply congrArg Finset.card
    exact filter_congr (fun p h => pair p ((membership _ _).mp h))

theorem overlap_law : OverlapLaw := by
  intro w D m
  obtain ⟨x,y⟩ := swap_law w D m
  exact ⟨common_cost m x,common_cost m y⟩

end BothWays
