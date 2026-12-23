import TwinColumns
import FastDepth

namespace Window.PrimeBand
open Window.K Window.Warning Window.Address

def stage (p b d x : ℕ) :=
  ((List.range p).map (fun j => x + p^d*j)).filter (fun y => decide (Seen (p^(d+1)) b y))

def aloud (p b : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | d+1 => (aloud p b d).flatMap (stage p b d)

variable {p b d x y n : ℕ}

theorem same_seen (w : Seen p b x) (same : y ≡ x [MOD p]) : Seen p b y :=
  ⟨(row_agrees _ same).trans w.1,(row_agrees _ same).trans w.2⟩

theorem first_seen (b x : ℕ) : Seen 1 b x := by
  simp [Seen,Int.ModEq]

theorem exact_list (pos : 0<p) (d x : ℕ) :
    x∈aloud p b d ↔ x < p^d ∧ Seen (p^d) b x := by
  induction d generalizing x with
  | zero =>
    rw [aloud,List.mem_singleton,pow_zero,and_iff_left (first_seen b x)]
    omega
  | succ d ih =>
    rw [aloud,List.mem_flatMap]
    have power := Nat.pow_dvd_pow p (Nat.le_succ d)
    have u : 0<p^d := by exact Nat.pow_pos pos
    constructor
    · rintro ⟨r,m,mem⟩
      obtain ⟨a,h⟩ := (ih r).mp m
      obtain ⟨l,ok⟩ := List.mem_filter.mp mem
      obtain ⟨j,lt,rfl⟩ := List.mem_map.mp l
      have up := Nat.mul_le_mul_left (p^d) (List.mem_range.mp lt)
      rw [pow_succ]
      rw [Nat.mul_succ] at up
      exact ⟨by omega,by rw [←pow_succ];exact of_decide_eq_true ok⟩
    · rintro ⟨low,valid⟩
      have h := same_seen (valid.lower power) (Nat.mod_modEq x (p^d))
      refine ⟨x%p^d,(ih _).mpr ⟨Nat.mod_lt _ u,h⟩,List.mem_filter.mpr
        ⟨List.mem_map.mpr ⟨x/p^d,List.mem_range.mpr ?_,Nat.mod_add_div x _⟩,decide_eq_true valid⟩⟩
      rwa [Nat.div_lt_iff_lt_mul u,Nat.mul_comm,←pow_succ]

theorem distinct_output (d b : ℕ) {x y : ℕ}
    (hx : x∈aloud 19 b d) (hy : y∈aloud 19 b d) : x=y := by
  have e := exact_list (b:=b) (by decide : 0<19) d
  obtain ⟨lx,a⟩ := (e x).mp hx
  obtain ⟨ly,c⟩ := (e y).mp hy
  exact ((exact19 d _ _).mp (a.same c)).eq_of_lt_of_lt lx ly

theorem alive (pos : 0<p) (late : Late n 16 b) (d : ℕ) :
    n%p^d ∈ aloud p b d :=
  (exact_list pos _ _).mpr ⟨Nat.mod_lt _ (Nat.pow_pos pos),
    same_seen (seen_hit late _) (Nat.mod_modEq n _)⟩

theorem stops {p b d : ℕ} (pos : 0<p) (empty : aloud p b d=[]) :
    ¬∃ n, Late n 16 b := by
  rintro ⟨n,h⟩
  have a := alive pos h d
  rw [empty] at a
  contradiction

def enough19 (b : ℕ) := Nat.clog 19 (2^(b/16+6))

theorem complete19 (h : Late n 16 b) : n∈aloud 19 b (enough19 b) := by
  have e := row_upper (by decide : 0<16) h.2.2
  have f : n < 19^enough19 b :=
    e.trans_le (Nat.le_pow_clog (by decide : 1<19) (2^(b/16+6)))
  simpa only [Nat.mod_eq_of_lt f] using alive (by decide : 0<19) h (enough19 b)

theorem check_late (b : ℕ) :
    (∃ n, Late n 16 b) ↔ ∃ n∈aloud 19 b (enough19 b), Late n 16 b :=
  ⟨fun ⟨n,h⟩ => ⟨n,complete19 h,h⟩,fun ⟨n,_,h⟩ => ⟨n,h⟩⟩

end Window.PrimeBand
