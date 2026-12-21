import ProbeTree

/- Worlds are the eight source/skip pairs. Every allowed onset and
   closing perturbation of a given world must return the requested
   answer. A test sees only the final level, never the battery. -/
noncomputable section
namespace Five
open Skip Tracks Reflow Payout ProbeTree ExamplePrice

inductive Cell where
  | fifteen
  | big
  | small
  | sixteen
  | both
  deriving DecidableEq

def cell (m : Mask) (j : Bool) : Cell :=
  match m.no15,m.no16,j with
  | true,false,_ => .fifteen
  | false,false,true => .big
  | false,false,false => .small
  | false,true,_ => .sixteen
  | true,true,_ => .both

def region : Cell → ℝ → Prop
  | .fifteen, x => 0.329 ≤ x ∧ x ≤ 0.330
  | .big, x => 0.4174002 ≤ x ∧ x ≤ 0.4174343
  | .small, x => 0.4178132 ≤ x ∧ x ≤ 0.4178473
  | .sixteen, x => 1.023 ≤ x ∧ x ≤ 1.024
  | .both, x => 1.027 ≤ x ∧ x ≤ 1.028

def run (m : Mask) (j : Bool) (x : ℝ) :=
  ∃ t z, Travel.permitted t ∧ errors 500 z ∧ endLevel m j t z = x

theorem quiet_ok (m : Mask) (j : Bool) : run m j (quiet m j) :=
  ⟨_,_,centered,calm,rfl⟩

theorem within {m : Mask} {j : Bool} {x : ℝ} (h : run m j x) :
    region (cell m j) x := by
  obtain ⟨t,z,p,q,e⟩ := h
  have box := (path m j p q).2
  rw [e] at box
  obtain ⟨l,u⟩ := box
  rcases m with ⟨a,b⟩
  cases a <;> cases b <;> cases j <;>
    norm_num [region,cell,band,Tubes.S] at l u ⊢ <;> constructor <;> linarith

theorem bank_floor (m : Mask) : 0.62534 < budget m := by
  rcases m with ⟨a,b⟩
  cases a <;> cases b <;>
    norm_num [budget,Reset.credits,moves,off,mode,Travel.plan,Drain.speed,
      Cross.splitRate,Tubes.rate,Tubes.S,unitPrice,mc2,Rhythm.lo]

theorem bank_cap : budget normal < 0.62535 := by
  norm_num [normal,budget,Reset.credits,moves,off,mode,Travel.plan,Drain.speed,
    Cross.splitRate,Tubes.rate,Tubes.S,unitPrice,mc2,Rhythm.lo]

theorem upper (m : Mask) : budget m < 0.64677 := by
  rw [← Payout.wallet m false centered calm]
  exact (cash_cap half_legal m false center still).trans_lt free_cap.2

variable {α β : Type}

def certified (q : Mask → Bool → α) (t : ProbeTree.Tree α) :=
  ∀ m j x, run m j x → ok t x ∧ fees t x ≤ budget m ∧ eval t x = q m j

def stable (q : Mask → Bool → α) := ∀ m, m ≠ normal → q m false = q m true

def decode (q : Mask → Bool → α) : Cell → α
  | .fifteen => q only15 false
  | .big => q normal true
  | .small => q normal false
  | .sixteen => q only16 false
  | .both => q Skip.both false

theorem collapse {q : Mask → Bool → α} (p : stable q) (m : Mask) (j : Bool) :
    decode q (cell m j) = q m j := by
  rcases m with ⟨a,b⟩
  have u := p only15 (by simp [only15,normal])
  have v := p only16 (by simp [only16,normal])
  have w := p Skip.both (by simp [Skip.both,normal])
  cases a <;> cases b <;> cases j <;> first | rfl | exact u | exact v | exact w

theorem label_stable (q : Mask → Bool → α) :
    stable q ↔ ∃ f : Cell → α, ∀ m j, f (cell m j) = q m j := by
  constructor
  · exact fun p => ⟨decode q,collapse p⟩
  · rintro ⟨f,h⟩ m n
    rw [← h,← h m true]
    rcases m with ⟨a,b⟩
    cases a <;> cases b <;> simp [cell,normal] at *

theorem relabeled {q : Mask → Bool → α} {t : ProbeTree.Tree α} (p : certified q t)
    (f : α → β) : certified (fun m j => f (q m j)) (relabel f t) := by
  intro m j x h
  obtain ⟨a,b,c⟩ := p m j x h
  exact ⟨(map_ok f t x).mpr a,(map_fees f t x).trans_le b,
    (map_eval f t x).trans (congrArg f c)⟩

theorem no_path_split {t : ProbeTree.Tree α} {m : Mask} (p : m ≠ normal)
    (a : ok t (quiet m false)) (b : ok t (quiet m true))
    (u : fees t (quiet m false) ≤ budget m) :
    trail t (quiet m false) = trail t (quiet m true) := by
  by_contra h
  have first := first_split t a b h
  have small := pow_le_pow_left₀ (abs_nonneg _) (SourceRead.small m) 2
  rw [sq_abs] at small
  have c := u.trans ((upper m).le.trans
    ((show (0.64677:ℝ) ≤ 300 by norm_num).trans (SourceRead.too_much p).le))
  exact (SourceRead.arithmetic m).not_ge
    (first.trans (mul_le_mul c small (sq_nonneg _) ((ProbeTree.nonneg t _).trans c)))

theorem necessary {q : Mask → Bool → α} {t : ProbeTree.Tree α} (p : certified q t) :
    stable q := by
  intro m skip
  obtain ⟨a,u,v⟩ := p _ _ _ (quiet_ok m false)
  obtain ⟨b,_,w⟩ := p _ _ _ (quiet_ok m true)
  exact v.symm.trans ((same_trail t (no_path_split skip a b u)).1.trans w)

end Five
