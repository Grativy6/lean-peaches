import SameFees

noncomputable section
namespace MustAsk
open Five ProbeTree FixedList Skip

variable {α : Type}

def prompts : ProbeTree.Tree α → ℝ → List Test
  | .leaf _, _ => []
  | .ask p l r, x => p :: ProbeTree.next p x (prompts l x) (prompts r x)

theorem bill (t : ProbeTree.Tree α) (x : ℝ) : total (prompts t x) = fees t x := by
  induction t with
  | leaf => rfl
  | ask p l r L R =>
    rw [prompts,fees]
    cases e : bit p x
    · simpa [total,ProbeTree.next,e] using congrArg (p.fee + ·) L
    · simpa [total,ProbeTree.next,e] using congrArg (p.fee + ·) R

theorem same (t : ProbeTree.Tree α) {x y : ℝ}
    (s : trail t x = trail t y) : prompts t x = prompts t y := by
  induction t with
  | leaf => rfl
  | ask p l r L R =>
    rw [trail,trail,List.cons.injEq] at s
    obtain ⟨a,b⟩ := s
    rw [prompts,prompts]
    by_cases e : bit p y = true
    · have h := R (by simpa [ProbeTree.next,a,e] using b)
      simp [ProbeTree.next,a,e,h]
    · have h := L (by simpa [ProbeTree.next,a,e] using b)
      simp [ProbeTree.next,a,e,h]

theorem witness (t : ProbeTree.Tree α) {x y : ℝ} (lt : x < y)
    (vx : ok t x) (vy : ok t y) (d : eval t x ≠ eval t y) :
    ∃ p, p ∈ prompts t x ∧ p ∈ prompts t y ∧ Meter.Meets ExamplePrice.noise p.fee x y p.mark := by
  induction t with
  | leaf => exact False.elim (d rfl)
  | ask p l r L R =>
    rw [ok] at vx vy
    rw [eval,eval] at d
    rw [prompts,prompts]
    cases a : bit p x
    · cases b : bit p y
      · simp [ProbeTree.next,a,b] at vx vy d
        obtain ⟨q,u,v,w⟩ := L vx.2 vy.2 d
        exact ⟨q,by simp [ProbeTree.next,a,u],by simp [ProbeTree.next,b,v],w⟩
      · exact ⟨p,by simp,by simp,ordered_cut a b vx.1 vy.1⟩
    · have b := PublicTrail.sorted p lt.le a
      simp [ProbeTree.next,a,b] at vx vy d
      obtain ⟨q,u,v,w⟩ := R vx.2 vy.2 d
      exact ⟨q,by simp [ProbeTree.next,a,u],by simp [ProbeTree.next,b,v],w⟩

/- Within one cell even the internal path is forced to be constant.
    Use the original certified boxes, which are tighter than the labels. -/
set_option maxHeartbeats 1200000 in
theorem tiny {m n : Mask} {j k : Bool} {x y : ℝ}
    (a : run m j x) (b : run n k y) (eq : cell m j = cell n k) :
    |y-x| ≤ 0.00005 := by
  have box {r : Mask} {big : Bool} {z : ℝ} (h : run r big z) :
      Tubes.holds (Tracks.band r big) z := by
    obtain ⟨u,v,hu,hv,rfl⟩ := h
    exact (Tracks.path r big hu hv).2
  obtain ⟨p,q⟩ := box a
  obtain ⟨l,u⟩ := box b
  rcases m with ⟨a₁,a₂⟩
  rcases n with ⟨b₁,b₂⟩
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> cases j <;> cases k <;>
    simp [cell] at eq
  all_goals
    norm_num [Tracks.band,Tubes.S] at p q l u
    rw [abs_le]
    constructor <;> linarith only [p,q,l,u]

theorem within_cell {q : Mask → Bool → α} {t : ProbeTree.Tree α} (h : certified q t)
    {m n : Mask} {j k : Bool} {x y : ℝ}
    (a : run m j x) (b : run n k y) (eq : cell m j = cell n k) :
    trail t x = trail t y := by
  by_contra diff
  obtain ⟨hx,price,_⟩ := h _ _ _ a
  have first := first_split t hx (h _ _ _ b).1 diff
  have gap := pow_le_pow_left₀ (abs_nonneg _) (tiny a b eq) 2
  rw [sq_abs] at gap
  have cost := price.trans (upper m).le
  have z := mul_le_mul cost gap (sq_nonneg _) (by norm_num)
  linarith only [z,first,Leaky.currency.2.2.1]

/-- The two middle histories can deserve one public answer. Nevertheless
    a reader which needs both expensive cuts must route them differently.
    Otherwise one path has to pay for both cuts. -/
theorem extra_bit {q : Mask → Bool → α} {t : ProbeTree.Tree α} (h : certified q t)
    (a : q normal true ≠ q normal false)
    (b : q only16 true ≠ q Skip.both true) {x y : ℝ}
    (left : run normal false x) (right : run only16 true y) :
    trail t x ≠ trail t y := by
  obtain ⟨i,j,hi,hj,ij,jb,d⟩ := left_pair
  obtain ⟨k,l,hk,hl,kb,kl,e⟩ := right_pair
  intro eq
  have together : trail t j = trail t k :=
    (within_cell h hj left rfl).trans (eq.trans (within_cell h right hk rfl))
  obtain ⟨pi,_,si⟩ := h _ _ _ hi
  obtain ⟨pj,cj,sj⟩ := h _ _ _ hj
  obtain ⟨pk,_,sk⟩ := h _ _ _ hk
  obtain ⟨pl,_,sl⟩ := h _ _ _ hl
  obtain ⟨p,_,p₁,cut₁⟩ := witness t ij pi pj (fun u => a (si.symm.trans (u.trans sj)))
  obtain ⟨r,p₂,_,cut₂⟩ := witness t kl pk pl (fun u => b (sk.symm.trans (u.trans sl)))
  rw [← same t together] at p₂
  have two : p ≠ r := by
    intro u
    subst r
    linarith only [cut₁.2.1,cut₂.1,jb,kb]
  have c₁ : 0.62381 < p.fee := pay cut₁ p.nonneg d (by norm_num [ExamplePrice.noise,ExamplePrice.kB])
  have c₂ : 0.00661 < r.fee := pay cut₂ r.nonneg e (by norm_num [ExamplePrice.noise,ExamplePrice.kB])
  have total := pair_price p₁ p₂ two
  rw [bill] at total
  linarith only [c₁,c₂,total,cj,bank_cap]

end MustAsk
