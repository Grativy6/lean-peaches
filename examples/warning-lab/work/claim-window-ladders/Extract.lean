import Seed

/- Keep the positions of successful leaves, preserving their count
   interpretation. A failed search entails no completeness claim. -/
namespace Window.Rung
open Window.K Window.Warning Window.Samples Window.Census

def weight (s : Seed) := 2^(s.v-s.a)
def load (xs : List Seed) := (xs.map weight).sum
def pick (k a r c : ℕ) :=
  let D := (along (r+stride k.log2 a) k).2 - (along r k).2
  if c=0 then ([] : List Seed) else [⟨r,a,D.trailingZeros⟩]

def gather (k B : ℕ) : ℕ → ℕ → ℕ → List Seed
  | 0,a,r => pick k a r ((check k k.log2 a r B 0).getD 0)
  | f+1,a,r =>
    match check k k.log2 a r B 0 with
    | some c => pick k a r c
    | none => gather k B f (a+1) r ++ gather k B f (a+1) (r+stride k.log2 a)

def allFrom (k B : ℕ) : ℕ → List Seed
  | 0 => []
  | i+1 => allFrom k B i ++ gather k B B 0 i

def seeds (k B : ℕ) := allFrom k B (2^k.log2)

def Ready (k B : ℕ) (xs : List Seed) := ∀ s ∈ xs, Live k s ∧ s.v ≤ B

structure Chart (k B a r c : ℕ) (xs : List Seed) : Prop where
  ok : Ready k B xs
  price : load xs = c
  contains (t : ℕ) (zero : 2^B ∣ ways (r+stride k.log2 a*t) k) :
    ∃ s ∈ xs, Fits k s (r+stride k.log2 a*t)

theorem base_zero {k B a r t w : ℕ} (hk : 0<k) (le : w ≤ B) (hi : w ≤ 2*a+2)
    (dv : 2^w ∣ slope k r (stride k.log2 a))
    (zero : 2^B ∣ ways (r+stride k.log2 a*t) k) : ways r k%2^w = 0 := by
  have d := dvd_trans (Nat.pow_dvd_pow _ le) zero
  have h := Window.Census.identical (Window.Binary.top k hk).2 hi dv t
  exact Eq.trans (Eq.symm h) (Nat.mod_eq_zero_of_dvd d)

theorem singleton_chart {k B a r c : ℕ} (hk : 0<k) (small : r < stride k.log2 a)
    (test : check k k.log2 a r B 0 = some c) :
    Chart k B a r c (pick k a r c) := by
  let D := slope k r (stride k.log2 a)
  let d := D.trailingZeros
  let w := min (min B (2*a+2)) d
  have low : w ≤ B := by unfold w;omega
  have cap : w ≤ 2*a+2 := by unfold w;omega
  have zap (miss : D%2^w=0 ∧ ways r k%2^w≠0) : Chart k B a r 0 [] := by
    refine ⟨by simp [Ready],rfl,?_⟩
    intro t zero
    exact (miss.2 (base_zero hk low cap (Nat.dvd_of_mod_eq_zero miss.1) zero)).elim
  simp only [check,closeAt,along_exact,Nat.zero_mod] at test
  split at test
  · rename_i miss
    rw [←Option.some.inj test]
    exact zap miss
  rename_i pass
  split at test
  · rename_i good
    obtain ⟨l,h,e,z⟩ := good
    have L : a ≤ d := l
    have H : d ≤ 2*a := h
    have E : d ≤ B := e
    have p : w = d := by unfold w;omega
    have div : D%2^d=0 := (Nat.mod_mod_of_dvd D
      (Nat.pow_dvd_pow _ (Nat.le_succ d))).symm.trans (by
        rw [show D%2^(d+1) = 2^d from z,Nat.mod_self])
    have root : ways r k %2^d = 0 := by
      by_contra ne
      apply pass
      change D%2^w = 0 ∧ ways r k%2^w ≠ 0
      rw [p]
      exact ⟨div,ne⟩
    have ec : 2^(d-a)=c := by
      rw [←Option.some.inj test]
      exact (ite_eq_left root).symm
    rw [←ec]
    have one : pick k a r (2^(d-a)) = [⟨r,a,d⟩] := by
      simp only [pick,along_exact,ite_eq_right (Nat.two_pow_pos _).ne']
      rfl
    rw [one]
    have stable : Stable k k.log2 a r d := by
      exact ⟨H,Eq.trans z (Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self d))).symm⟩
    constructor
    · intro s hs
      rw [List.mem_singleton] at hs
      subst s
      exact ⟨⟨small,L,stable,Nat.dvd_of_mod_eq_zero root⟩,E⟩
    · simp [load,weight]
    · intro t _
      exact ⟨_,List.mem_singleton_self _,Nat.add_mul_mod_self_left _ _ _⟩
  · contradiction

theorem ready_append {k B : ℕ} {x y : List Seed} (h : Ready k B x) (g : Ready k B y) :
    Ready k B (x++y) := by
  intro s hs
  rcases List.mem_append.mp hs with l|r
  · exact h _ l
  · exact g _ r

theorem fork {k B a r c d : ℕ} {x y : List Seed}
    (l : Chart k B (a+1) r c x) (h : Chart k B (a+1) (r+stride k.log2 a) d y) :
    Chart k B a r (c+d) (x++y) := by
  have eq : stride k.log2 (a+1) = stride k.log2 a*2 := Nat.pow_succ _ _
  refine ⟨ready_append l.ok h.ok,?_,?_⟩
  · rw [load,List.map_append,List.sum_append]
    exact congrArg₂ (· + ·) l.price h.price
  · intro t zero
    obtain ⟨u,e|e⟩ := Nat.even_or_odd' t
    · rw [e,←Nat.mul_assoc,←eq] at zero ⊢
      obtain ⟨s,hs,fit⟩ := l.contains u zero
      exact ⟨s,List.mem_append_left _ hs,fit⟩
    · have ew : r+stride k.log2 a*t = r+stride k.log2 a+stride k.log2 (a+1)*u := by
        rw [e,eq];ring
      rw [ew] at zero ⊢
      obtain ⟨s,hs,fit⟩ := h.contains u zero
      exact ⟨s,List.mem_append_right _ hs,fit⟩

end Window.Rung
