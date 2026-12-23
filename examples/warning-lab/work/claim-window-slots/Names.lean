import Halved
namespace Window.Slots
open Window.Warning Window.Settling Window.Rung Window.Samples Window.Census Window.Difference

-- For the worked examples, replace the long theoretical suffix by the
-- much smaller measured starting classes. This proof of uniqueness per
-- class uses only their actual 2-adic roots.
theorem one_branch {k B x y : ℕ} {S : Finset Seed} {s : Seed}
    (hk : 16≤k) (table : Table k B S) (mem : s∈S)
    (low : cost k + B ≤ budget k)
    (hx : Extra x k) (hy : Extra y k) (lo : budget k≤x.log2) (lt : x<y)
    (fx : Fits k s x) (fy : Fits k s y) : False := by
  have pk : 0<k := by omega
  obtain ⟨R,card,z⟩ := roots_of_seeds pk S (fun a ha => (table.good a ha).1) table.apart
  obtain ⟨h,v⟩ := table.good _ mem
  have same := same_prefix pk h v (low.trans lo) lt.le hx hy fx fy
  rw [Nat.modEq_iff_dvd] at same
  exact one_at_most hk (card.trans table.size) z hx hy lo (by exact_mod_cast same)
    (jump pk h v (low.trans lo) lt hx hy fx fy)

theorem table20 : Table 20 10 (seeds 20 10).toFinset := by
  apply from_search (by decide) twenty_tree
  · decide +kernel
  · unfold Apart
    decide +kernel

def separates (k w : ℕ) (S : Finset Seed) :=
  ∀ a∈S, ∀ b∈S,
    let d := 2^(min w (k.log2+min a.a b.a))
    a.r%d = b.r%d → a=b

theorem identifies {k w x y : ℕ} {S : Finset Seed} {a b : Seed}
    (split : separates k w S) (ha : a∈S) (hb : b∈S) (ax : Fits k a x) (byy : Fits k b y)
    (same : x%2^w=y%2^w) : a=b := by
  let d := min w (k.log2+min a.a b.a)
  have eq : x ≡ y [MOD 2^d] := (show x ≡ y [MOD 2^w] from same).of_dvd
    (Nat.pow_dvd_pow _ (min_le_left _ _))
  have e : x ≡ a.r [MOD 2^d] := Nat.ModEq.of_dvd
    (Nat.pow_dvd_pow _ (by unfold d;omega : d≤k.log2+a.a)) ax
  have f : y ≡ b.r [MOD 2^d] := Nat.ModEq.of_dvd
    (Nat.pow_dvd_pow _ (by unfold d;omega : d≤k.log2+b.a)) byy
  exact split _ ha _ hb (e.symm.trans (eq.trans f))

def Limited (k w : ℕ) :=
  ∀ x y : ℕ, Extra x k → Extra y k → x≠2*k+1 → y≠2*k+1 → x%2^w=y%2^w → x=y

theorem limited {k B w : ℕ} {S : Finset Seed}
    (hk : 16≤k) (table : Table k B S) (split : separates k w S)
    (small : B≤2*k) (low : cost k + B ≤ budget k)
    (frontEnd : ∀ n, n<2^budget k → Extra n k → n=2*k+1) :
    Limited k w := by
  have assign (n : ℕ) (h : Extra n k) (ne : n≠2*k+1) :
      budget k≤n.log2 ∧ ∃ a∈S, Fits k a n := by
    have := (power_iff _ _).mp h
    exact ⟨(Nat.le_log2 (by omega : n≠0)).mpr (le_of_not_gt fun l => ne (frontEnd n l h)),
      table.cover n (dvd_trans (Nat.pow_dvd_pow _ small) (halfway_divides _ _ h))⟩
  intro x y hx hy ex ey e
  obtain ⟨lx,a,ha,fx⟩ := assign x hx ex
  obtain ⟨ly,b,hb,fy⟩ := assign y hy ey
  have label := identifies split ha hb fx fy e
  subst b
  rcases lt_trichotomy x y with lt|eq|gt
  · exact (one_branch hk table ha low hx hy lx lt fx fy).elim
  · exact eq
  · exact (one_branch hk table ha low hy hx ly gt fy fx).elim

set_option exponentiation.threshold 1200000

theorem low_four : Limited 16 4 :=
  limited (by decide) table16 (by unfold separates;decide +kernel)
    (by decide) (by decide) fun n h => (million_bits n
      (h.trans_le (Nat.pow_le_pow_right (by decide) (by decide : budget 16≤1048572)))).mp

theorem low_eight18 : Limited 18 8 :=
  limited (by decide) table18 (by rw [points];unfold separates;decide +kernel)
    (by decide) (by decide) fun n h => (eighteen_million n
      (h.trans_le (Nat.pow_le_pow_right (by decide) (by decide : budget 18≤1048578)))).mp

theorem low_eight20 : Limited 20 8 :=
  limited (by decide) table20 (by unfold separates;decide +kernel)
    (by decide) (by decide) fun n h => (twenty_prefix n
      (h.trans_le (Nat.pow_le_pow_right (by decide) (by decide : budget 20≤262146)))).mp

end Window.Slots
