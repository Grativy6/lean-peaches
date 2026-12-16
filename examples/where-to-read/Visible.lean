import GapOnly

/-! The selector knows only the first position. The reader now sees
both the absolute address and its response. -/
namespace PrimeWorkshop.Column
open Handle

def good (decode : ℕ → ℕ → ℕ) (x : Case) (i : ℕ) :=
  0 < i ∧ i < x.n ∧ decode i (reading x.n x.g i) = x.p

def visible (N b : ℕ) :=
  ∃ (select : ℕ → ℕ) (decode : ℕ → ℕ → ℕ) (L : Finset ℕ), L.card ≤ b ∧
    ∀ x : Case, ask x ≤ N → clear x →
      select (ask x) ∈ L ∧ good decode x (select (ask x))

/-- A single address i for all cases with first position s. -/
def handles (s i : ℕ) (dec : ℕ → ℕ → ℕ) :=
  ∀ x : Case, ask x = s → clear x → good dec x i

def limit (s : ℕ) := min (next s + s - 2) (next (next s) - 1)
def allowed (s i : ℕ) := s ≤ i ∧ i ≤ limit s

variable {s i p : ℕ} {x : Case} {dec : ℕ → ℕ → ℕ}

theorem span (pos : 0 < s) : s ≤ limit s := by
  have := (after s).1
  have := (after (next s)).1
  unfold limit
  omega

def pureCase (pos : 0 < s) (lt : s < p) (pr : p.Prime) : Case :=
  ⟨p+(s-1),p,p,⟨pr,by omega,by omega⟩,dvd_refl _⟩

theorem pure_ask (pos : 0 < s) (lt : s < p) (pr : p.Prime) :
    ask (pureCase pos lt pr) = s := by simp [pureCase,ask,gap,Nat.sub_add_cancel pos]

theorem pure_clear (pos : 0 < s) (lt : s < p) (pr : p.Prime) :
    clear (pureCase pos lt pr) :=
  (pr.coprime_iff_not_dvd.mpr (edge (pureCase pos lt pr).ok).1).gcd_eq_one

theorem pure_miss (pos : 0 < s) (lt : s < p) (pr : p.Prime)
    (ok : handles s i dec) (out : i < s ∨ p ≤ i) : dec i 1 = p := by
  let y := pureCase pos lt pr
  obtain ⟨a,b,e⟩ := ok y (pure_ask ..) (pure_clear ..)
  have unit : reading y.n y.g i = 1 := by
    apply Nat.Coprime.gcd_eq_one
    apply pr.coprime_iff_not_dvd.mpr
    intro d
    have h := band.mp (show hit y i from ⟨a,b,Nat.dvd_gcd (dvd_refl _) d⟩)
    rw [show ask y = s from pure_ask ..] at h
    change s ≤ i ∧ i < p at h
    omega
  rw [unit] at e
  exact e

theorem required (pos : 0 < s) (ok : handles s i dec) : allowed s i := by
  obtain ⟨lt,pq⟩ := after s
  obtain ⟨lt',pr⟩ := after (next s)
  have high := (ok (tight s pos) (tight_ask pos) (tight_clear pos)).2.1
  change i < next s + (s-1) at high
  have conflict : ¬(i < s ∨ next (next s) ≤ i) := by
    intro bad
    have a := pure_miss pos lt pq ok (by omega)
    have b := pure_miss pos (lt.trans lt') pr ok bad
    omega
  unfold allowed limit
  omega

/-- For a group whose smallest first position is s, the only possible
missed target is the next prime after s. -/
def interpret (s i r : ℕ) := if i < largest r then largest r else next s

theorem serve (start : s ≤ ask x) (early : ask x ≤ i) (le : i ≤ limit s)
    (pre : clear x) : good (interpret s) x i := by
  have lt : ask x < x.p := x.ok.2.2
  have low := soon (start.trans_lt lt) x.ok.1
  have high : i < x.n := by
    have := x.ok.2
    unfold limit at le
    unfold ask gap at *
    omega
  have pos := (query_first x).1.1.trans_le early
  refine ⟨pos,high,?_⟩
  by_cases fresh : i < x.p
  · have success := (readable (band.mpr ⟨early,fresh⟩) pre).2.2
    rw [interpret,success,ite_eq_left fresh]
  have same : next s = x.p := by
    by_contra h
    have z := soon (lt_of_le_of_ne low h) x.ok.1
    unfold limit at le
    omega
  have small : largest (reading x.n x.g i) ≤ i := by
    apply Finset.sup_le
    intro q mem
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp mem
    obtain ⟨test,dv⟩ := Nat.dvd_gcd_iff.mp d
    exact (clear_top pre _ pr test (Frontier.bound pr high.le dv)).trans (by omega)
  rw [interpret,ite_eq_right (not_lt_of_ge small),same]

theorem possible (pos : 0 < s) :
    (∃ f, handles s i f) ↔ allowed s i :=
  ⟨fun ⟨_,ok⟩ => required pos ok,fun h =>
    ⟨interpret s,fun _ eq pre => serve eq.ge (eq.le.trans h.1) h.2 pre⟩⟩

end PrimeWorkshop.Column
