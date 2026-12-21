import Hidden

/- Recover a genuinely populated collision on the never-changed
   prefix even when history weights within larger cells are unknown. -/
noncomputable section
namespace TruePair
open Pattern Flow GapWord Loss Futures Report Earned Hidden Masks Finset
variable {μ : Tree} {w : Rates} {N D : ℕ}

def history (μ : Tree) (p : Word) (d : ℕ) :=
  ∃ u v : Word, u.length=d ∧ v.length=d ∧ u≠v ∧
    clocks (u++p)=clocks (v++p) ∧ 0<μ (u++p) ∧ 0<μ (v++p)

theorem only (μ : Tree) (p : Word) :
    history μ p 3 ↔ 0<μ (swap 1 true ++ p) ∧ 0<μ (swap 1 false ++ p) := by
  constructor
  · rintro ⟨u,v,l,k,d,g,x,y⟩
    obtain ⟨e,rfl,rfl⟩ :=
      (Loss.forced (b:=1) (l.trans k.symm) d ((one_date _ _).mpr g)).2.2 l
    cases e
    · exact ⟨y,x⟩
    exact ⟨x,y⟩
  rintro ⟨x,y⟩
  exact ⟨_,_,length 1 true,length 1 false,distinct 1,(one_date _ _).mp (agree p 1),x,y⟩

theorem quiet_pair (h : Shows μ w) (a : Law w) (N : ℕ) (e : Bool) :
    μ (swap 1 e ++ List.replicate N false) = w (N+3) (N+3) := by
  let p := List.replicate N false
  have p0 : changes p=0 := by simp [p,empty_count]
  have eq (z : Bool) : changes (z::(!z)::p)=1 := by cases z <;> simp [changes,p0]
  let u := e :: (!e) :: p
  have q : ways (GapWord.last u) (changes u)=1 := by
    have b : 0<GapWord.last u := by
      have g := count_le u
      have v : changes u=1 := eq e
      omega
    obtain ⟨i,l⟩ := Nat.exists_eq_succ_of_ne_zero b.ne'
    rw [l,show changes u=1 from eq e]
    simp [ways]
  change μ (true::u) = _
  rw [unique_children h a u q,weight,GapWord.last]
  simp [u,p]

/-- This tests indivisible cases on individual words, not on averages. -/
def paidReport (w : Rates) (N D : ℕ) :=
  Law w ∧ ∃ μ : Tree, Shows μ w ∧ ∃ K,
    Hidden.counted μ K D ∧ 0<μ (List.replicate K false) ∧
    ∃ (p : Word) (d : ℕ), p.length=N ∧ N+d=K ∧ history μ p d

theorem equivalent :
    paidReport w N D ↔ accepts w 0 N D := by
  constructor
  · rintro ⟨a,μ,h,K,c,q,p,d,l,e,u,v,k,g,apart,same,x,y⟩
    have quiet := Hidden.positive h q
    have z := congrArg Prod.fst (Device.alone K)
    change GapWord.last _ = 0 at z
    rw [weight,List.length_replicate,z] at quiet
    refine ⟨a,K,Hidden.units h c,quiet,p,u,v,l,?_,?_,apart,(one_date _ _).mpr same,
      Hidden.positive h x,Hidden.positive h y⟩
    · rw [List.length_append,k,l];omega
    rw [List.length_append,g,l];omega
  intro x
  obtain ⟨a,c,q,hit⟩ := bridge.mp x
  have h := canonical a
  refine ⟨a,weight w,h,N+3,canonical_units c,?_,List.replicate N false,3,List.length_replicate,rfl,
    (only _ _).mpr ?_⟩
  · have z : GapWord.last (List.replicate (N+3) false)=0 := congrArg Prod.fst (Device.alone _)
    rwa [weight,List.length_replicate,z]
  rw [quiet_pair h a,quiet_pair h a]
  exact ⟨hit,hit⟩

/-- A past is singled out even if the observer keeps only its count. -/
def uniqueCount (p : Word) :=
  ∀ q : Word, q.length=p.length → changes q=changes p → q=p

theorem single_cells {p : Word} (u : uniqueCount p) :
    ways (GapWord.last p) (changes p)=1 ∧ ways (GapWord.last (true::p)) (changes (true::p))=1 := by
  constructor
  · rw [← number p.length _ _ (in_range p)]
    apply card_eq_one.mpr
    refine ⟨p,?_⟩
    ext z
    rw [member,mem_singleton]
    exact ⟨fun h => u z h.1 h.2.2,by rintro rfl;exact ⟨rfl,rfl,rfl⟩⟩
  rw [GapWord.last,changes,ways,← total_count]
  apply card_eq_one.mpr
  refine ⟨p,?_⟩
  ext z
  rw [by_count,mem_singleton]
  exact ⟨fun h => u z h.1 h.2,by rintro rfl;exact ⟨rfl,rfl⟩⟩

theorem required {p : Word} (a : optimal w 0 p.length D) (h : Shows μ w) (u : uniqueCount p) :
    history μ p 3 := by
  have law := a.1.1
  obtain ⟨a₀,a₁⟩ := single_cells u
  have finish (q : Word) (len : q.length=p.length+2) (born : 0<GapWord.last q)
      (free : μ q=weight w q) : 0<μ (true::q) := by
    have range := in_range q
    have gone : weight w (false::q) = 0 := by
      rw [weight,GapWord.last,List.length_cons,len,Endpoints.at_first (ends a) (by omega)]
      simp [born.ne']
    have share := Hidden.present h (false::q)
    rw [gone,mul_zero] at share
    have yes := (ends a).2.2.2.trans_le
      (show w (p.length+3) (p.length+3) ≤ weight w q by
        rw [weight,len]
        have e : GapWord.last q ≤ p.length+2 := by omega
        linarith only [Flow.split law _ _ e,law.nonneg (p.length+3) (GapWord.last q) (by omega)])
    linarith only [h.fork q,share,yes,free]
  rw [only]
  constructor
  · exact finish (true::false::p) rfl (by simp [GapWord.last])
      (unique_children h law (false::p) a₀ true)
  exact finish (false::true::p) rfl (by simp [GapWord.last])
    (unique_children h law (true::p) a₁ false)

end TruePair
