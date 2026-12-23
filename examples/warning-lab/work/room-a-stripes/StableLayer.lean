import SampleFlow
import WideTree

noncomputable section
namespace Stripes.Frequency
open Stripes.Tree Density Polynomial Phase Window.Settling

variable {k b a d c v code H x e N : ℕ}

theorem change_at (rem : k%2^e=b) (q : ℕ)
    (ok : secure e a d (q-totalCost a d c) c) :
    C ((2:ℤ)^q) ∣ onDisk a d (segment k c) - onDisk a d (segment b c) := by
  have dv : 2^e ∣ 2^e*(k/2^e) := dvd_mul_right _ _
  have h := segment_change (k:=b) dv ok
  have eq : 2^e*(k/2^e)+b=k := by rw [←rem,Nat.div_add_mod]
  rw [eq] at h
  exact dvd_trans (map_dvd C (pow_dvd_pow (2:ℤ) (by omega))) h

theorem keep_layer {p q : ℤ[X]} {m l : ℕ} (layer : Layer p v m)
    (dv : C ((2:ℤ)^l) ∣ q-p) (le : v+1 ≤ l) : Layer q v m := by
  have h := layer.add_high (dvd_trans (map_dvd C (pow_dvd_pow (2:ℤ) le)) dv)
  rwa [add_sub_cancel] at h

theorem keep_word {p q : ℤ[X]} {h l : ℕ} {u : ℤ}
    (word : (2:ℤ)^h ∣ p.eval u) (dv : C ((2:ℤ)^l) ∣ q-p) (le : h ≤ l) :
    (2:ℤ)^h ∣ q.eval u := by
  obtain ⟨b,hb⟩ := dv
  have eq := congrArg (eval u) hb
  rw [eval_sub,eval_C_mul] at eq
  rw [sub_eq_iff_eq_add.mp eq]
  exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ le) _) word

theorem stable_layer (rem : k%2^52=K) (pos : 0 < d) (lower : d ≤ v)
    (jet : checkJet K a d c v code) (ok : stable a d c v code H x)
    (word : code ≠ 0 → (2:ℤ)^(v+(H-d)) ∣
        (onDisk a d (segment K c)).eval ((x/2^d:ℕ):ℤ)) :
    Layer (onDisk a d (segment k c)) v (extra code) ∧
    (code ≠ 0 → (2:ℤ)^(v+(H-d)) ∣
      (onDisk a d (segment k c)).eval ((x/2^d:ℕ):ℤ)) := by
  have layer := jet_layer jet pos lower
  simp only [stable,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  have high : v+1 ≤ precision v code d H := le_max_left _ _
  rcases ok.2 with first|⟨⟨z,safe⟩,other⟩
  · have dv := change_at rem _ first
    refine ⟨keep_layer layer dv high,fun nz => keep_word (word nz) dv ?_⟩
    rw [precision,ite_eq_right nz]
    exact le_max_right _ _
  · refine ⟨?_,fun nz => (nz z).elim⟩
    have cases : k%2^53=K ∨ k%2^53=K+2^52 := by unfold K at *;omega
    rcases cases with base|lift
    · exact keep_layer layer (change_at base _ safe) high
    · exact keep_layer (jet_layer other pos lower) (change_at lift _ safe) high

theorem small_guard {y : ℕ} (lo : y < 2^H) (H0 : 50 ≤ H)
    (wide : c ≤ k) (ready : Ready k y H c)
    (small : degree2 (onDisk y H (segment k c)) ≤ 1)
    (room : degree2 (onDisk y H (segment k c))=1 → y ≤ c ∨ 2^50 ≤ y)
    (guarded : Guarded k N) (above : H ≤ N) :
    Settled k N y H (degree2 (onDisk y H (segment k c))) (samples c y H) := by
  have eq := same_symbol lo ready wide
  have sym := symbol_eq (k:=k) lo
  have quiet : Quiet k y H := by
    refine ⟨by omega,fun low => ?_⟩
    by_cases old : degree2 (onDisk y H (segment k c))=1
    · have le := (room old).resolve_right (by omega)
      have pos : 1 ≤ samples c y H := by rw [samples,ite_eq_left le];omega
      omega
    · omega
  have z := quiet_loss guarded lo H0 quiet (n:=N-H) (by omega)
  unfold Settled
  rw [z]
  omega

theorem stable_leaf (rem : k%2^52=K) (test : accept K a d c v code H x)
    (ok : stable a d c v code H x) (guarded : Guarded k N) (above : 55 ≤ N) :
    d ≤ 55 ∧ Settled k N a d (extra code) (early a c) := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at test
  obtain ⟨⟨⟨⟨pos,min,dh,_,le,lo,cut⟩,price⟩,pass⟩,claim⟩ := test
  have word (nz : code ≠ 0) := claim.resolve_left nz
  obtain ⟨layer,hit⟩ := stable_layer rem pos min pass ok
    (fun nz => old_word (word nz).1.2.1 (word nz).2)
  simp only [stable,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨wide,limit,free⟩ := ok.1
  have count : samples c a d=early a c := by
    have t : rank c a d=0 := Nat.div_eq_of_lt (by omega)
    simp [samples,t,early]
  have atLeast : c ≤ k := le.trans (rem ▸ Nat.mod_le _ _)
  refine ⟨by omega,?_⟩
  rw [← layer.degree,← count]
  apply shallow_merge lo dh (by omega : H ≤ N)
  · rw [layer.degree,extra];split <;> omega
  intro y low fit
  by_cases z : code=0
  · rw [extra,ite_eq_left z] at layer
    rw [ite_eq_left z] at price
    have g := Lift.under_zero layer (y/2^d) (H-d)
    rw [descendant _ dh fit] at g
    exact small_guard low wide atLeast (descend_ready dh fit g (by omega))
      (by rw [g.degree];decide) (by rw [g.degree];omega) guarded (by omega)
  · rw [extra,ite_eq_right z] at layer
    rw [ite_eq_right z] at price
    obtain ⟨⟨bound,fix,_⟩,_⟩ := word z
    obtain ⟨u,hu,g⟩ := linear_refine layer (short_word dh bound) (hit z) (short_word dh low)
    rw [descendant _ dh fit] at g
    apply small_guard low wide atLeast (descend_ready dh fit g (by omega))
      (by rw [g.degree];split <;> omega) _ guarded (by omega)
    rw [g.degree]
    split
    · rename_i eq
      have ex := Nat.mod_add_div x (2^d)
      have ey := Nat.mod_add_div y (2^d)
      rw [eq,fit] at ey
      rw [fix] at ex
      omega
    · omega

end Stripes.Frequency
