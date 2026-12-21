import Assign

/- With two allowed allocations per cell and the past fixed through
   the first new gap, which pasts keep both paths? Chronologically
   d=true selects HCC and d=false selects CHC. -/
noncomputable section
namespace Bit
open GapWord Pattern Flow Hidden Earned Bundle Packets Masks TruePair Loss
variable {μ : Tree} {w : Rates} {N D : ℕ} {p : Word}

theorem carried (a : optimal w 0 N D) (h : Shows μ w) (l : p.length=N) (d : Bool) :
    μ (swap 1 d ++ p) = μ (d::(!d)::p) := by
  let v := d::(!d)::p
  have len : v.length=N+2 := by simp [v,l]
  have r : 0<GapWord.last v := by cases d <;> simp [v,GapWord.last]
  have g := in_range v
  have t := present h (false::v)
  rw [weight,List.length_cons,GapWord.last,len,Endpoints.at_first (ends a) (by omega),
    ite_eq_right r.ne',mul_zero] at t
  change μ (true::v)=μ v
  linarith only [t,h.nonneg (false::v),h.fork v]

def hide (w : Rates) (N D : ℕ) (p : Word) (d : Bool) :=
  ∃ μ, keeps μ w N D ∧ tagged μ N D ∧ μ (swap 1 d ++ p)=0

theorem path (a : optimal w 0 N D) (l : p.length=N) (d : Bool) :
    hide w N D p d ↔ Even (group ((!d)::p)).card := by
  let z := (!d)::p
  have len : z.length=N+1 := by simp [z,l]
  by_cases h : 0<GapWord.last z
  · rw [← Assign.edge a len h d]
    constructor
    · rintro ⟨μ,k,t,c⟩
      rw [carried a k.shown l d] at c
      exact ⟨μ,k,t,c⟩
    rintro ⟨μ,k,t,c⟩
    exact ⟨μ,k,t,(carried a k.shown l d).trans c⟩
  have low : changes z=0 := by have := count_le z;omega
  have q : changes p=0 := by cases d <;> simp [z,changes] at low; exact low
  have one : (group z).card=1 := by rw [Bundle.size,show GapWord.last z=0 by omega,low];rfl
  change _ ↔ Even (group z).card
  rw [one]
  refine iff_of_false ?_ (by decide)
  rintro ⟨μ,k,_,gone⟩
  have live := TruePair.required (w:=w) (D:=D) (p:=p) (by rwa [l]) k.shown
    ((Ends.extreme p).mpr (.inl q))
  obtain ⟨x,y⟩ := (only _ _).mp live
  cases d
  · exact y.ne' gone
  exact x.ne' gone

theorem after_change (a : optimal w 0 N D) (l : p.length=N) :
    hide w N D p false ↔ Even (N.choose (changes p)) := by
  rw [path a l,Bundle.size]
  simp [GapWord.last,changes,ways,l]

theorem after_hold (a : optimal w 0 N D) (l : p.length=N) :
    hide w N D p true ↔ Even (ways (GapWord.last p) (changes p)) := by
  rw [path a l,Bundle.size];rfl

theorem survives (a : optimal w 0 N D) (l : p.length=N) :
    (∀ μ, keeps μ w N D → tagged μ N D → history μ p 3) ↔
      Odd (ways (GapWord.last p) (changes p)) ∧ Odd (N.choose (changes p)) := by
  rw [← Nat.not_even_iff_odd,← Nat.not_even_iff_odd,← after_hold a l,← after_change a l]
  constructor
  · intro g
    constructor
    · rintro ⟨μ,k,t,z⟩
      exact ((only _ _).mp (g μ k t)).1.ne' z
    rintro ⟨μ,k,t,z⟩
    exact ((only _ _).mp (g μ k t)).2.ne' z
  rintro ⟨x,y⟩ μ k t
  apply (only _ _).mpr
  exact ⟨lt_of_le_of_ne (k.shown.nonneg _) (fun e => x ⟨μ,k,t,e.symm⟩),
    lt_of_le_of_ne (k.shown.nonneg _) (fun e => y ⟨μ,k,t,e.symm⟩)⟩

end Bit
