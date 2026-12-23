import EveryMenu
namespace Window.Menu
open Window.K Window.Warning Window.Meters

/-- Even the row ending and all forward count readings at this precision. -/
def Together (m k d x y : ℕ) :=
  x ≡ y [MOD m^d] ∧ ∀ i : ℕ, ways (x+i) k ≡ ways (y+i) k [MOD m^d]

def carries (m k d n : ℕ) := decide (m^d ≤ ways n k)

def Separates {Z : Type} (m k d b : ℕ) (mark : ℕ → Z) :=
  ∀ x y, k<x → k<y → Together m k d x y → mark x=mark y →
    (ways x k=2^b ↔ ways y k=2^b)

variable {m k d b n a : ℕ}

theorem enough (hi : 2^b<m^d) (same : ways n k ≡ 2^b [MOD m^d]) :
    ways n k=2^b ↔ carries m k d n=false := by
  simp only [carries,decide_eq_false_iff_not,not_le]
  exact ⟨fun h => h.symm ▸ hi,fun h => same.eq_of_lt_of_lt h hi⟩

theorem bit_works (hi : 2^b<m^d) : Separates m k d b (carries m k d) := by
  intro x y _ _ t mark
  have e := t.2 0
  rw [Nat.add_zero,Nat.add_zero] at e
  constructor
  · intro a
    have r : ways y k ≡ 2^b [MOD m^d] := by rw [a] at e;exact e.symm
    exact (enough hi r).mpr (by rw [←mark,carries,a];simp [hi.not_ge])
  · intro a
    have r : ways x k ≡ 2^b [MOD m^d] := by rwa [a] at e
    exact (enough hi r).mpr (by rw [mark,carries,a];simp [hi.not_ge])

theorem shadow {x y z : ℕ} (h : x ≡ y [MOD k.factorial*z]) :
    x ≡ y [MOD z] ∧ ∀ i : ℕ, ways (x+i) k ≡ ways (y+i) k [MOD z] :=
  ⟨h.of_dvd (dvd_mul_left _ _),fun i =>
    Nat.ModEq.mul_left_cancel' (Nat.factorial_ne_zero _) (congruence _ (h.add_right i)).2⟩

/-- Shift a genuine hit. All later counts retain their low digits too.
    An extra power of two in the step makes the new count a proved miss. -/
def echo (m k b a d : ℕ) := a+k.factorial*((2^(b+1))*m^d)

theorem echo_eq (a k b m d : ℕ) : echo m k b a d ≡ a [MOD k.factorial*(2^(b+1)*m^d)] :=
  Nat.add_mod_right _ _

theorem echo_full (a k b m d : ℕ) : Together m k d (echo m k b a d) a := by
  have e := shadow (echo_eq a k b m d)
  exact ⟨e.1.of_dvd (dvd_mul_left _ _),fun i => (e.2 i).of_dvd (dvd_mul_left _ _)⟩

theorem echo_high (hm : 0<m) (k b a d : ℕ) : a<echo m k b a d := by
  unfold echo
  have := Nat.factorial_pos k
  exact Nat.lt_add_of_pos_right (by positivity)

theorem echo_misses (hm : 0<m) (pos : 0<k) (h : ways a k=2^b) (d : ℕ) :
    ¬Extra (echo m k b a d) k := by
  have large := lt_of_lt_of_le (grows a k pos)
    (ways_mono_runs _ _ _ (Nat.succ_le_of_lt (echo_high hm k b a d)))
  have eq := ((shadow (echo_eq a k b m d)).2 0).of_dvd (dvd_mul_right (2^(b+1)) (m^d))
  rw [h] at large
  simp only [Nat.add_zero,h] at eq
  exact miss large eq

theorem echo_history (hm : 1<m) (a k b : ℕ) (hi : k<a) (h : ways a k=2^b) :
    History m k (2^b) (echo m k b a) := by
  refine ⟨fun d => hi.trans (echo_high (Nat.lt_trans Nat.one_pos hm) k b a d),?_,?_,?_⟩
  · intro i j le
    unfold echo
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hm le) (Nat.two_pow_pos _))
      (Nat.factorial_pos _)) _
  · intro i j ij
    exact ((echo_full a k b m j).1.of_dvd (Nat.pow_dvd_pow _ ij)).trans (echo_full a k b m i).1.symm
  · intro d
    simpa only [Nat.add_zero,h] using (echo_full a k b m d).2 0

theorem one_bit_exact (m k b d : ℕ) (hm : 1<m) (pos : 0<k)
    (yes : Realizes k b) (wide : 2^b<m^d) (Z : Type) :
    (∃ mark : ℕ → Z, Separates m k d b mark) ↔ Nontrivial Z := by
  constructor
  · rintro ⟨mark,sep⟩
    obtain ⟨a,hi,g⟩ := yes
    let n := echo m k b a d
    have hi' : k<n := hi.trans (echo_high (Nat.lt_trans Nat.one_pos hm) k b a d)
    refine ⟨mark n,mark a,?_⟩
    intro same
    have e := (sep n a hi' hi (echo_full a k b m d) same).mpr g
    exact echo_misses (Nat.lt_trans Nat.one_pos hm) pos g d ((power_iff _ _).mpr ⟨hi',b,e⟩)
  · rintro ⟨z,w,ne⟩
    refine ⟨fun i => if carries m k d i then z else w,?_⟩
    intro x y hx hy both same
    apply bit_works wide x y hx hy both
    by_cases e : carries m k d x=true <;> by_cases f : carries m k d y=true <;>
      simp_all [Ne.symm ne]

end Window.Menu
