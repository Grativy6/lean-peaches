import LastCases
namespace Window.Amp
open Window.K Window.Warning

-- Each observer sees one scaled remainder at each consecutive modulus.
-- We keep the indexing explicit, including both outer endpoints.
def receipt (k n a x : ℕ) (i : Fin (k+a+1)) :=
  (L k*x) % (n+a-i.val)

theorem read_iff (k n a x y : ℕ) :
    receipt k n a x=receipt k n a y ↔ x ≡ y [MOD spacing k n a] := by
  rw [funext_iff,same_spacing]
  have cell (i : Fin (k+a+1)) :
      receipt k n a x i=receipt k n a y i ↔ n+a-i.val ∣ L k*distance x y := by
    change L k*x ≡ L k*y [MOD n+a-i.val] ↔ _
    rw [←Nat.ModEq.comm,Nat.modEq_iff_dvd,Nat.cast_mul,Nat.cast_mul,←mul_sub,
      ←Int.natAbs_dvd_natAbs,Int.natAbs_mul]
    rfl
  exact ⟨fun f i h => (cell ⟨i,Nat.lt_succ_of_le h⟩).mp (f _),
    fun h i => (cell i).mpr (h _ (Nat.le_of_lt_succ i.isLt))⟩

theorem check_iff {k n : ℕ} (lo : k≤n) (x a : ℕ) :
    Agrees k n x a ↔ receipt k n a x=receipt k n a (ways n k) := by
  rw [read_iff,exact_record lo]

def Unique (k n a : ℕ) :=
  ∀ x y, Near k n x → Near k n y → receipt k n a x=receipt k n a y → x=y

theorem unique_iff {k n : ℕ} (hk : 0<k) (far : 2*k≤n) (a : ℕ) :
    Unique k n a ↔ Fixed k n a := by
  rw [fixed_iff hk far]
  constructor
  · intro h
    exact ⟨fun _ => 0,fun x y p q s _ => h x y p q ((read_iff _ _ _ _ _).mpr s)⟩
  · rintro ⟨f,h⟩ x y l r e
    exact h _ _ l r ((read_iff _ _ _ _ _).mp e) (Subsingleton.elim _ _)

def Ambiguous (k n a : ℕ) :=
  ∃ x, Near k n x ∧ Agrees k n x a ∧ x≠ways n k

theorem possible {k n a : ℕ} (hk : 0<k) (far : 2*k≤n) (h : Ambiguous k n a) :
    ¬Fixed k n a := by
  obtain ⟨x,p,q,ne⟩ := h
  exact fun yes => ne ((short_decode hk far yes x).mp ⟨p,q⟩)

theorem previous {k n a s : ℕ} (hk : 0<k) (far : 2*k≤n) (real : ways n k=s)
    (space : top k n+spacing k n a<s) : Ambiguous k n a := by
  have e := (width_rule hk far _).mp (true_near n k hk far)
  have p := spacing_pos (by omega : k<n) a
  refine ⟨s-spacing k n a,(width_rule hk far _).mpr ⟨by omega,by omega⟩,?_,by omega⟩
  rw [exact_record (by omega),real,Nat.modEq_iff_dvd' (by omega)]
  rw [show s-(s-spacing k n a)=spacing k n a by omega]

theorem later_unique {k n : ℕ} (hk : 0<k) (far : 3*k<n) (x : ℕ) :
    (Near k n x ∧ Agrees k n x (cutoff k n)) ↔ x=ways n k :=
  short_decode hk (by omega) (shortest hk far).2.1 _

end Window.Amp
