import Masks
import Window

/- Arbitrary nonnegative history weights. The only links to the
   clocks are the prefix sum law and the exact observed *cell* totals.
   No equality of weights within a fibre is assumed. -/
noncomputable section
namespace Hidden
open Pattern Flow GapWord Masks Finset
abbrev Tree := Word → ℝ

structure Shows (μ : Tree) (w : Rates) : Prop where
  nonneg : ∀ p, 0≤μ p
  fork : ∀ p, μ p = μ (false::p) + μ (true::p)
  totals : ∀ n r f, r≤n → (∑ p ∈ fibre n r f, μ p) = cell w n r f

def counted (μ : Tree) (n D : ℕ) :=
  0<D ∧ ∀ p : Word, p.length=n → ∃ a : ℕ, D*μ p = a

variable {w : Rates} {μ : Tree} {n r f D : ℕ}

theorem canonical (h : Law w) : Shows (weight w) w := by
  refine ⟨paid h,cylinder h,?_⟩
  intro n r f l
  calc
    _ = ∑ _ ∈ fibre n r f, w n r := by
      apply sum_congr rfl
      intro p a
      obtain ⟨eq,t,_⟩ := (member _ _ _ _).mp a
      rw [weight,eq,t]
    _ = _ := by rw [sum_const,nsmul_eq_mul,number n r f l,cell]

theorem present (h : Shows μ w) (p : Word) : μ p ≤ (ways (last p) (changes p):ℝ) * weight w p := by
  let n := p.length
  let r := last p
  let f := changes p
  have inp : p ∈ fibre n r f := (member _ _ _ _).mpr ⟨rfl,rfl,rfl⟩
  have t := single_le_sum (f:=μ) (fun q _ => h.nonneg q) inp
  rw [h.totals n r f (in_range p),cell] at t
  -- A positive value requires positive per-pattern weight. It may
  -- exceed the average within a fibre, so the coefficient matters.
  exact t

theorem positive (h : Shows μ w) {p} (a : 0<μ p) : 0<weight w p := by
  exact pos_of_mul_pos_right (a.trans_le (present h p)) (Nat.cast_nonneg _)

theorem equal (h : Shows μ w) (p : Word) (one : ways (last p) (changes p)=1) :
    μ p = weight w p := by
  let n := p.length
  let r := last p
  let f := changes p
  have inp : p ∈ fibre n r f := (member _ _ _ _).mpr ⟨rfl,rfl,rfl⟩
  have c := (number n r f (in_range p)).trans one
  obtain ⟨q,z⟩ := Finset.card_eq_one.mp c
  have eq : p=q := Finset.mem_singleton.mp (z ▸ inp)
  have sum := h.totals n r f (in_range p)
  rw [z,← eq,sum_singleton,cell,show ways r f=1 from one,Nat.cast_one,one_mul] at sum
  exact sum

theorem low (h : Shows μ w) (p : Word) (l : changes p ≤ 1) : μ p = weight w p := by
  apply equal h
  have range := count_le p
  rcases eq_or_lt_of_le l with one|none
  · rw [one]
    rw [one] at range
    obtain ⟨i,e⟩ := Nat.exists_eq_succ_of_ne_zero (show last p≠0 by omega)
    simp [e,ways]
  have q : changes p=0 := by omega
  have quiet : last p=0 := by
    rw [(empty_count p).mp q]
    exact congrArg Prod.fst (Device.alone _)
  rw [quiet,q]
  rfl

theorem unique_children (h : Shows μ w) (l : Law w) (p : Word)
    (one : ways (last p) (changes p)=1) (e : Bool) :
    μ (e::p)=weight w (e::p) := by
  have held : μ (false::p)=weight w (false::p) := equal h _ one
  cases e
  · exact held
  linarith only [held,h.fork p,cylinder l p,equal h p one]

theorem units (h : Shows μ w) (c : counted μ n D) : Units.counted w n D := by
  refine ⟨c.1,?_⟩
  intro r l
  let f := if r=0 then 0 else 1
  have one : ways r f=1 := by cases r <;> simp [f,ways]
  obtain ⟨p,eq⟩ := card_eq_one.mp ((number n r f l).trans one)
  have inp : p ∈ fibre n r f := by rw [eq];exact mem_singleton_self _
  obtain ⟨m,d,t⟩ := (member _ _ _ _).mp inp
  obtain ⟨a,paid⟩ := c.2 p m
  have single : ways (last p) (changes p)=1 := by rwa [d,t]
  rw [equal h p single,weight,m,d] at paid
  exact ⟨a,paid⟩

theorem canonical_units (c : Units.counted w n D) : counted (weight w) n D := by
  refine ⟨c.1,?_⟩
  intro p l
  rw [weight,l]
  exact c.2 _ ((in_range p).trans_eq l)

end Hidden
