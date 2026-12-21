import Bucket

/- A fixed integer gain. The onset level can move independently on every
   pulse. Only the nominal unit scale and the uncertainty bound are shared.
   All box endpoints are in trillionths. -/
noncomputable section
namespace Drain
open Leaky ExamplePrice Tubes Cross Bucket

def speed : ℝ := rate splitRate
def lawful (g h : ℕ) : Prop := h ≤ S ∧ g*h ≤ S
def wiggle (h : ℕ) (t : ℕ → ℝ) := ∀ i, |t i - 1| ≤ rate h

def states (g : ℕ) (f : ℝ) (t : ℕ → ℝ) := trace speed f (fun i => keep g (t i))
def input (g : ℕ) (f : ℝ) (t : ℕ → ℝ) (n : ℕ) := speed * states g f t n + f

theorem next (g : ℕ) (f : ℝ) (t : ℕ → ℝ) (n : ℕ) :
    states g f t (n+1) = keep g (t n) (input g f t n) := by
  rw [states,trace]; rfl

theorem limits {g h : ℕ} (law : lawful g h) {t : ℕ → ℝ} (e : wiggle h t) (i : ℕ) :
    0 ≤ t i ∧ (g:ℝ) * (1 - t i) ≤ 1 := by
  have h₁ : (h:ℝ) ≤ S := by exact_mod_cast law.1
  have h₂ : (g:ℝ)*h ≤ S := by exact_mod_cast law.2
  have l := (abs_le.mp (e i)).1
  have u : rate h ≤ 1 := by rw [rate,div_le_iff₀ scale_pos]; linarith
  refine ⟨by linarith, (mul_le_mul_of_nonneg_left (show 1-t i ≤ rate h by linarith)
    (Nat.cast_nonneg (α:=ℝ) g)).trans ?_⟩
  rw [rate,← mul_div_assoc,div_le_iff₀ scale_pos]
  linarith

theorem honest {g h : ℕ} (law : lawful g h) {t : ℕ → ℝ} (e : wiggle h t)
    {f : ℝ} (p : 0 ≤ f) (n : ℕ) :
    0 ≤ states g f t n ∧ 0 ≤ input g f t n ∧
    0 ≤ release g (t n) (input g f t n) ∧
    states g f t (n+1) + release g (t n) (input g f t n) = input g f t n := by
  have nonneg (i : ℕ) : 0 ≤ states g f t i := by
    induction i with
    | zero => simp [states,trace]
    | succ i ih =>
      have l := limits law e i
      have v : 0 ≤ input g f t i := add_nonneg (mul_nonneg valid_split.1 ih) p
      rw [next,keep]
      exact sub_nonneg.mpr (release_bound (Nat.cast_nonneg (α:=ℝ) g) l.2 v l.1).2
  have l := limits law e n
  have v : 0 ≤ input g f t n := add_nonneg (mul_nonneg valid_split.1 (nonneg n)) p
  exact ⟨nonneg n,v,(release_bound (Nat.cast_nonneg (α:=ℝ) g) l.2 v l.1).1,
    by rw [next,keep,sub_add_cancel]⟩

def amount (g x y : ℕ) := min S (g * (x-y))
def out (g h : ℕ) (z : Box) : Box :=
  ⟨z.l - amount g (z.u+h) S, z.u - amount g z.l (S+h)⟩

theorem amount_eq (g x y : ℕ) :
    (amount g x y : ℝ) = min (S:ℝ) ((g:ℝ) * max 0 ((x:ℝ)-y)) := by
  unfold amount
  rw [Nat.cast_min,Nat.cast_mul]
  rcases le_total x y with l|l
  · rw [Nat.sub_eq_zero_of_le l,Nat.cast_zero,max_eq_left (sub_nonpos.mpr (show (x:ℝ) ≤ y by exact_mod_cast l))]
  · rw [Nat.cast_sub l,max_eq_right (sub_nonneg.mpr (show (y:ℝ) ≤ x by exact_mod_cast l))]

theorem scale_release (g : ℕ) (t u : ℝ) :
    S * release g t u = min (S:ℝ) ((g:ℝ) * max 0 ((S:ℝ)*u-S*t)) := by
  rw [release,mul_min_of_nonneg _ _ scale_pos.le,mul_one,mul_left_comm (S:ℝ),
    mul_max_of_nonneg _ _ scale_pos.le,mul_zero,mul_sub]

theorem out_ok {g h : ℕ} {t u : ℝ} {z : Box} (j : |t - 1| ≤ rate h)
    (hu : holds z u) (p : 0 ≤ keep g t u) : holds (out g h z) (keep g t u) := by
  have a := (le_div_iff₀ scale_pos).mp (show |t-1| ≤ (h:ℝ)/S from j)
  have hmul : |(t-1)*S| ≤ h := by rw [abs_mul,abs_of_pos scale_pos]; exact a
  obtain ⟨l,r⟩ := abs_le.mp hmul
  have lo : (amount g z.l (S+h):ℝ) ≤ S * release g t u := by
    rw [amount_eq,scale_release,Nat.cast_add]
    exact min_le_min le_rfl (mul_le_mul_of_nonneg_left
      (max_le_max le_rfl (by linarith [hu.1])) (Nat.cast_nonneg (α:=ℝ) g))
  have hi : S * release g t u ≤ (amount g (z.u+h) S:ℝ) := by
    rw [amount_eq,scale_release,Nat.cast_add]
    exact min_le_min le_rfl (mul_le_mul_of_nonneg_left
      (max_le_max le_rfl (by linarith [hu.2])) (Nat.cast_nonneg (α:=ℝ) g))
  have good : 0 ≤ (S:ℝ) * keep g t u := mul_nonneg scale_pos.le p
  have sub : amount g z.l (S+h) ≤ z.u := by
    have w : (amount g z.l (S+h):ℝ) ≤ z.u := by unfold keep at good; linarith [hu.2]
    exact_mod_cast w
  unfold holds out
  dsimp only
  rw [Nat.cast_sub sub]
  refine ⟨?_,by unfold keep; linarith [hu.2]⟩
  rcases le_total (amount g (z.u+h) S) z.l with q|q
  · rw [Nat.cast_sub q]
    unfold keep
    linarith [hu.1]
  · rw [Nat.sub_eq_zero_of_le q,Nat.cast_zero]; exact good

def near (x y : Box) : Bool :=
  decide (x.u ≤ y.l + 35100000) && decide (y.u ≤ x.l + 35100000)

def nextBox (g h f : ℕ) (z : Box) := out g h (raw splitRate f z)

def check (g h : ℕ) (finish : Box → Box → Bool) : ℕ → Box → Box → Bool
  | 0, x, y => finish x y
  | n+1, x, y =>
    let u := nextBox g h A x
    let v := nextBox g h B y
    near u v && check g h finish n u v

theorem near_ok {x y : Box} {u v : ℝ} (hx : holds x u) (hy : holds y v)
    (e : near x y = true) : |v-u| ≤ 0.0000351 := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp e
  have a' : (x.u:ℝ) ≤ y.l + 35100000 := by exact_mod_cast of_decide_eq_true a
  have b' : (y.u:ℝ) ≤ x.l + 35100000 := by exact_mod_cast of_decide_eq_true b
  rcases hx with ⟨l,r⟩
  rcases hy with ⟨s,t⟩
  norm_num only [S,Nat.cast_ofNat] at l r s t
  rw [abs_le]
  constructor <;> linarith

def pair (g : ℕ) (t v : ℕ → ℝ) (n : ℕ) (x y : Box) :=
  holds x (states g a t n) ∧ holds y (states g b v n)

theorem advance {g h : ℕ} (law : lawful g h) {t v : ℕ → ℝ}
    (ht : wiggle h t) (hv : wiggle h v) {i : ℕ} {x y : Box} (p : pair g t v i x y) :
    pair g t v (i+1) (nextBox g h A x) (nextBox g h B y) := by
  have u := (honest law ht (show 0 ≤ a by linarith [params.1]) (i+1)).1
  have w := (honest law hv (show 0 ≤ b by linarith [params.2.2.1]) (i+1)).1
  unfold pair
  rw [next,next]
  rw [next] at u w
  exact ⟨out_ok (ht i) (raw_ok price_a p.1) u, out_ok (hv i) (raw_ok price_b p.2) w⟩

def dim (g : ℕ) (t v : ℕ → ℝ) (i : ℕ) :=
  ∀ E : ℝ, 0 ≤ E → E ≤ 70 → E * (states g b v (i+1) - states g a t (i+1))^2 < 4*noise

theorem check_ok {g h : ℕ} (law : lawful g h) {t v : ℕ → ℝ}
    (ht : wiggle h t) (hv : wiggle h v) {i n : ℕ} {x y : Box}
    {finish : Box → Box → Bool} (p : pair g t v i x y)
    (test : check g h finish n x y = true) :
    (∀ j, i ≤ j → j < i+n → dim g t v j) ∧
    ∃ u w, finish u w = true ∧ pair g t v (i+n) u w := by
  induction n generalizing i x y with
  | zero => exact ⟨fun j hj e => by omega,x,y,test,p⟩
  | succ n ih =>
    have step := advance law ht hv p
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp test
    obtain ⟨poor,u,w,q,e⟩ := ih step r
    rw [show i+n.succ=i+1+n by omega]
    refine ⟨?_,u,w,q,e⟩
    intro j lo hi
    rcases lo.eq_or_lt with same|later
    · subst j
      exact fun _ ep ec => too_close ep ec (near_ok step.1 step.2 l)
    · exact poor j later hi

theorem init (g : ℕ) (t v : ℕ → ℝ) : pair g t v 0 point point := by
  simp [pair,holds,point,states,trace]

end Drain
