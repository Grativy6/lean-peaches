import Price71

namespace OneLast
open Window.Three Window.Prefix Window.Exponents Window.Hundred
set_option maxHeartbeats 8000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 32768

def z73 := 52042205971322133393582626270416
def z79 := 4568149190816053931214474972624016
def z81 := 37002008445610036842837247278254416

theorem move {b m N f z w : ℕ} (test : ℕ → Bool)
    (big : 0<m) (dest : m*f=N) (pos : 0<N)
    (old : b%m=z) (read : test (b%N)=true)
    (only : ∀ j ∈ List.range f, test (z+m*j)=true → z+m*j=w) :
    b%N=w := by
  have below : b%N/m<f := (Nat.div_lt_iff_lt_mul big).mpr (by
    rw [Nat.mul_comm,dest];exact Nat.mod_lt _ pos)
  have eq : b%N=z+m*(b%N/m) := by
    have E := Nat.mod_add_div (b%N) m
    rwa [Nat.mod_mod_of_dvd b (show m∣N from ⟨_,dest.symm⟩),old,eq_comm] at E
  exact eq.trans (only _ (List.mem_range.mpr below) (eq ▸ read))

theorem high73 {n b : ℕ} (ok : Fits 11502 16 n b) :
    original (b%level73) ∨ b%level73=z73 := by
  rcases one_left ok with old|label
  · left
    exact panel_step (f:=73) (m:=nextPeriod) (N:=level73) (by decide) (by decide) (by decide)
      set12 (by decide +kernel) (by decide +kernel) paid12 ok old
  · right
    exact move (f:=73) (allSee group12) (by decide) (by decide) (by decide)
      label (panels set12 (by decide +kernel) (by decide +kernel) ok) (by decide +kernel)

theorem high79 {n b : ℕ} (ok : Fits 11502 16 n b) :
    original (b%level79) ∨ b%level79=z79 := by
  rcases high73 ok with old|label
  · left
    exact panel_step (f:=79) (m:=level73) (N:=level79) (by decide) (by decide) (by decide)
      set13 (by decide +kernel) (by decide +kernel) paid13 ok old
  · right
    exact move (f:=79) (allSee group13) (by decide) (by decide) (by decide)
      label (panels set13 (by decide +kernel) (by decide +kernel) ok) (by decide +kernel)

theorem high81 {n b : ℕ} (ok : Fits 11502 16 n b) :
    original (b%level81) ∨ b%level81=z81 := by
  rcases high79 ok with old|label
  · left
    exact panel_step (f:=3) (m:=level79) (N:=level81) (by decide) (by decide) (by decide)
      set14 (by decide +kernel) (by decide +kernel) paid14 ok old
  · right
    exact move (f:=3) (allSee group14) (by decide) (by decide) (by decide)
      label (panels set14 (by decide +kernel) (by decide +kernel) ok) (by decide +kernel)

theorem beyond : Reaches 11502 16 level81 z81 := by
  obtain ⟨n,b,h,t⟩ := real_label unlimited
  refine ⟨n,b,h,?_⟩
  rcases high81 h with old|e
  · have bound : b%level81 < nextPeriod := by
      have small : 32 < nextPeriod := by decide
      unfold original at old;omega
    have u := Nat.mod_mod_of_dvd b (by decide : nextPeriod∣level81)
    rw [Nat.mod_eq_of_lt bound,t] at u
    rw [u] at old
    exact absurd old (by unfold original;decide)
  · exact e

theorem range {i : ℕ} (lo : 71 ≤ i) (hi : i ≤ 82) :
    32 < Nat.lcmUpto i ∧ Nat.lcmUpto i ∣ level81 ∧ ¬original (z81%Nat.lcmUpto i) := by
  have T : ∀ j ∈ List.range 83, 71 ≤ j → 32 < Nat.lcmUpto j ∧ Nat.lcmUpto j ∣ level81 ∧
      ¬(z81%Nat.lcmUpto j ≤ 16 ∨ z81%Nat.lcmUpto j = 32) := by decide +kernel
  exact T _ (List.mem_range.mpr (by omega)) lo

theorem before {i : ℕ} (lo : 71 ≤ i) (hi : i ≤ 82) (r : ℕ) :
    Reaches 11502 16 (Nat.lcmUpto i) r ↔ original r ∨ r=z81%Nat.lcmUpto i := by
  obtain ⟨big,dv,_⟩ := range lo hi
  constructor
  · rintro ⟨n,b,h,rfl⟩
    rw [←Nat.mod_mod_of_dvd b dv]
    rcases high81 h with old|z
    · left
      rw [Nat.mod_eq_of_lt (by unfold original at old;omega : b%level81 < Nat.lcmUpto i)]
      exact old
    · right;rw [z]
  rintro (a|rfl)
  · exact old_rows big a
  · obtain ⟨n,b,k,z⟩ := beyond
    exact ⟨n,b,k,by rw [←z,Nat.mod_mod_of_dvd _ dv]⟩

theorem after {i : ℕ} (lo : 71 ≤ i) (hi : i ≤ 82) (r : ℕ) :
    Reaches 11503 16 (Nat.lcmUpto i) r ↔ original r := by
  refine ⟨?_,fun h => old_rows (range lo hi).1 h⟩
  rintro ⟨n,b,h,rfl⟩
  exact (all_twelve lo hi).mpr le_rfl h

end OneLast
