import Upper

/-! Any two examples agree on a spurious extra prime.
Three explicit examples together recover the exact common divisor. -/
namespace PrimeWorkshop.Growth

def missed (I : List ℕ) :=
  legal 820 3 I ∧ panel 820 I ≠ 1 ∧ ∀ p ∈ core, ¬ p ∣ panel 820 I

def product4 := 269*271*809*811
def firstThree : List ℕ := [410,260,15]
def secondThree : List ℕ := [328,260,15]
def thirdThree : List ℕ := [82,20,344]

set_option maxRecDepth 24000
set_option maxHeartbeats 64000000

theorem all_four {I : List ℕ} (h : missed I) : product4 ∣ panel 820 I := by
  have each (p : ℕ) (hp : p ∈ last) : p ∣ panel 820 I := by
    obtain ⟨q,hq,_,d⟩ := upper_three p hp _ h.1 h.2.1
    rcases Finset.mem_insert.mp hq with eq|mem
    · exact eq ▸ d
    exact (h.2.2 q mem d).elim
  unfold product4
  exact (by decide +kernel : Nat.Coprime (269*271*809) 811).mul_dvd_of_dvd_of_dvd
    ((by decide +kernel : Nat.Coprime (269*271) 809).mul_dvd_of_dvd_of_dvd
      ((by decide +kernel : Nat.Coprime 269 271).mul_dvd_of_dvd_of_dvd
        (each 269 (by decide)) (each 271 (by decide))) (each 809 (by decide)))
    (each 811 (by decide))

theorem three_receipts : missed firstThree ∧ missed secondThree ∧ missed thirdThree ∧
    Nat.gcd (panel 820 firstThree) (Nat.gcd (panel 820 secondThree) (panel 820 thirdThree)) =
      product4 := by
  unfold missed legal
  decide +kernel

theorem exact_common (d : ℕ) :
    (∀ I, missed I → d ∣ panel 820 I) ↔ d ∣ product4 := by
  constructor
  · intro h
    obtain ⟨a,b,c,e⟩ := three_receipts
    rw [←e]
    exact Nat.dvd_gcd (h _ a) (Nat.dvd_gcd (h _ b) (h _ c))
  exact fun le _ h => dvd_trans le (all_four h)

def pairList (a b : ℕ) := [41,2,5,43,7,a,b]

theorem covers_pair : ∀ t ∈ ([(3,163),(3,409),(163,409)] : List (ℕ × ℕ)),
    PrimeRoutes.valid (pairList t.1 t.2).toFinset ∧
      scan 820 (pairList t.1 t.2) 3 0 = true := by
  unfold PrimeRoutes.valid
  decide +kernel

theorem triangle {I : List ℕ} (h : missed I) :
    (3 ∣ panel 820 I ∨ 163 ∣ panel 820 I) ∧
    (3 ∣ panel 820 I ∨ 409 ∣ panel 820 I) ∧
    (163 ∣ panel 820 I ∨ 409 ∣ panel 820 I) := by
  have two (a b : ℕ) (mem : (a,b) ∈ ([(3,163),(3,409),(163,409)] : List (ℕ × ℕ))) :
      a ∣ panel 820 I ∨ b ∣ panel 820 I := by
    obtain ⟨pr,check⟩ := covers_pair _ mem
    obtain ⟨p,hp,_,d⟩ := works pr check _ h.1 h.2.1
    have out : p ∉ core := fun e => h.2.2 p e d
    simp [pairList,core] at hp out
    grind
  exact ⟨two 3 163 (by decide),two 3 409 (by decide),two 163 409 (by decide)⟩

theorem two_never_suffice {I J : List ℕ} (a : missed I) (b : missed J) :
    ∃ p ∈ ({3,163,409} : Finset ℕ), p.Prime ∧ ¬p ∣ product4 ∧
      p ∣ Nat.gcd (panel 820 I) (panel 820 J) := by
  obtain ⟨x,y,z⟩ := triangle a
  obtain ⟨u,v,w⟩ := triangle b
  by_cases m : 3 ∣ panel 820 I ∧ 3 ∣ panel 820 J
  · exact ⟨3,by decide,by decide,by decide,Nat.dvd_gcd m.1 m.2⟩
  by_cases n : 163 ∣ panel 820 I ∧ 163 ∣ panel 820 J
  · exact ⟨163,by decide,by decide,by decide,Nat.dvd_gcd n.1 n.2⟩
  exact ⟨409,by decide,by decide,by decide,Nat.dvd_gcd (by tauto) (by tauto)⟩

/-- With a fourth column, two requests differing at just one position
now suffice to refute every one-prime completion of the same core. -/
theorem split_four :
    panel 820 [41,36,2] = 195 ∧
    legal 820 4 [41,36,2,40] ∧ panel 820 [41,36,2,40] = 3 ∧
    legal 820 4 [41,36,2,10] ∧ panel 820 [41,36,2,10] = 13 ∧
    ∀ p ∈ core, ¬p ∣ 3 ∧ ¬p ∣ 13 := by
  unfold legal
  decide +kernel

theorem no_single_completion (p : ℕ) : ¬serves 820 4 (insert p core) := by
  intro ok
  obtain ⟨_,left,l,right,r,off⟩ := split_four
  obtain ⟨a,ha,pr,d⟩ := ok _ left (by rw [l];decide)
  obtain ⟨b,hb,_,e⟩ := ok _ right (by rw [r];decide)
  rw [l] at d
  rw [r] at e
  have ap := (Finset.mem_insert.mp ha).resolve_right fun h => (off _ h).1 d
  have bp := (Finset.mem_insert.mp hb).resolve_right fun h => (off _ h).2 e
  rw [bp,←ap] at e
  exact pr.not_dvd_one (by simpa using Nat.dvd_gcd d e)

#print axioms exact_common
#print axioms two_never_suffice
#print axioms no_single_completion

end PrimeWorkshop.Growth
