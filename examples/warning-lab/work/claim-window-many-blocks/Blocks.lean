import CompactCount
noncomputable section
namespace Window.Many
open Finset Window.High Window.Block Window.K Window.Warning

variable {u d x y b i : ℕ}

def size (u d r : ℕ) := 2^u*d+2*r-1
def count (u d r x : ℕ) := ways (row u x) (size u d r)
def signed (n i : ℕ) : R := (-1:R)^i * n.choose i
def chunk (u a m x : ℕ) := run (2^u*x) (2^u*a) m
def skipped (u d x : ℕ) := ∏ a ∈ range d, chunk u a (2^u-1) x

theorem signed_next (n i : ℕ) : ((i+1:ℕ):R)*signed n (i+1)=
    (((i+1:ℕ):R)-((n+1:ℕ):R))*signed n i := by
  have a := congrArg (fun v : ℕ => (v:R)) (adjacent n i)
  rw [choose_eq,choose_eq] at a
  push_cast at a ⊢
  rw [signed,signed,pow_succ]
  linear_combination -(-1:R)^i*a

theorem before_edge (hu : 1≤u) (lt : i < 2^u) (p : 0 < i) (b : ℕ) :
    ∃ f : R, ∀ x : ℕ, part ((2^u*x:ℕ):R) (2^u*b+i)=2*(x:R)*f := by
  have miss : ¬2^u∣2^u*b+i := fun h =>
    lt.not_ge (Nat.le_of_dvd p ((Nat.dvd_add_right (dvd_mul_right _ _)).mp h))
  obtain ⟨f,F⟩ := small_dvd (2^u*b+i) (u-1) (by rwa [Nat.sub_add_cancel hu])
  refine ⟨f,fun x => ?_⟩
  have v : ((2^u*b+i:ℕ):R)*(2*(x:R)*f)=((2^u*x:ℕ):R) := by
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,show (2:R)^u=2*2^(u-1) by
      rw [←pow_succ',Nat.sub_add_cancel hu],F]
    ring
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega : 2^u*b+i≠0) :
    ((2^u*b+i:ℕ):R)≠0)
  rw [part_mul (show ((2^u*b+i:ℕ):R)∣((2^u*x:ℕ):R) from ⟨_,v.symm⟩),v]

theorem run_chunk (pos : 0 < x) (b : ℕ) (lt : i < 2^u) :
    signed (row u x) (2^u*b+i) = signed (row u x) (2^u*b)*chunk u b i x := by
  induction i with
  | zero => simp [chunk,run]
  | succ i ih =>
    let j := 2^u*b+i+1
    have h := signed_next (row u x) (2^u*b+i)
    rw [row_next _ pos,ih (by omega)] at h
    have d : ((j:ℕ):R)∣((2^u*x:ℕ):R) := by
      apply dvd_trans (small_dvd j u ?_) ((cast_dvd _ _).mpr (dvd_mul_right _ _))
      intro m
      have c := dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ u)) m
      rw [show j=2^u*b+(i+1) by unfold j;omega] at c
      exact lt.not_ge (Nat.le_of_dvd (Nat.succ_pos _) ((Nat.dvd_add_right
        (dvd_mul_right _ _)).mp c))
    have e := part_mul d
    rw [←Nat.add_assoc,chunk,run,prod_range_succ,←Nat.add_assoc]
    change _ = _*(chunk u b i x*(1-part ((2^u*x:ℕ):R) j))
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by unfold j;omega : j ≠ 0) : (j:R)≠0)
    rw [show j=2^u*b+i+1 from rfl] at e ⊢
    linear_combination h + signed (row u x) (2^u*b)*chunk u b i x*e


theorem through_blocks (pos : 0 < x) (u d : ℕ) :
    signed (row u x) (2^u*d) = signed (x-1) d * skipped u d x := by
  induction d with
  | zero => simp [signed,skipped]
  | succ d ih =>
    have lt := Nat.sub_lt (Nat.two_pow_pos u) (by decide : 0<1)
    have low := run_chunk pos d lt
    rw [ih] at low
    have top := signed_next (row u x) (2^u*d+(2^u-1))
    rw [show 2^u*d+(2^u-1)+1=2^u*(d+1) by
            rw [mul_add,mul_one];have := Nat.two_pow_pos u;omega,
        row_next _ pos,low,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at top
    have sm := signed_next (x-1) d
    rw [Nat.sub_add_cancel pos] at sm
    have eq : skipped u (d+1) x=skipped u d x * chunk u d (2^u-1) x := by
      rw [skipped,prod_range_succ];rfl
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero u two_ne)
      (Nat.cast_ne_zero.mpr (Nat.succ_pos d).ne' : ((d+1:ℕ):R)≠0))
    rw [eq]
    linear_combination top - (2:R)^u*skipped u d x * chunk u d (2^u-1) x*sm

theorem unit_chunk (hu : 1≤u) (lt : i < 2^u) (b : ℕ) :
    (∀ x, Block.One (chunk u b i x)) ∧ Smooth (chunk u b i) := by
  induction i with
  | zero => exact ⟨fun _ => by simp [chunk,run,Block.One],fun _ _ => by simp [chunk,run]⟩
  | succ i ih =>
    obtain ⟨one,sm⟩ := ih (by omega)
    obtain ⟨f,F⟩ := before_edge hu lt (Nat.succ_pos _) b
    have step : chunk u b (i+1) = fun x => chunk u b i x * (1-2*(x:R)*f) := by
      funext x
      rw [chunk,run,prod_range_succ,F];rfl
    rw [step]
    refine ⟨fun x => (one _).mul ⟨-(x*f),by ring⟩,sm.mul ?_⟩
    exact fun _ _ => ⟨-f,by ring⟩

theorem unit_skip (hu : 1≤u) (d : ℕ) :
    (∀ x, Block.One (skipped u d x)) ∧ Smooth (skipped u d) := by
  induction d with
  | zero => exact ⟨fun _ => by simp [skipped,Block.One],fun _ _ => by simp [skipped]⟩
  | succ d ih =>
    obtain ⟨f,g⟩ := unit_chunk hu (Nat.sub_lt (Nat.two_pow_pos u) (by decide : 0<1)) d
    have e : skipped u (d+1)=fun x => skipped u d x * chunk u d (2^u-1) x := by
      funext x;rw [skipped,prod_range_succ];rfl
    rw [e]
    exact ⟨fun x => (ih.1 _).mul (f _),ih.2.mul g⟩

end Window.Many
