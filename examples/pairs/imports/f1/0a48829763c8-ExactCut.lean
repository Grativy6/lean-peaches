import SeventeenCosts

namespace TwoSides
open Window.K Window.Warning Window.High
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 5000

-- The same product test can be run at any nonnegative precision.
def load (b s : ℕ) (N t : ℤ) := low s t * partner b s N (low s t)
def shuts (b s : ℕ) (N t : ℤ) := high (b+b) N < load b s N t

theorem low_low {s u : ℕ} (h : s≤u) (x : ℤ) : low s (low u x)=low s x :=
  Int.emod_emod_of_dvd _ (pow_dvd_pow _ h)
theorem low_le {s u : ℕ} (h : s≤u) (x : ℤ) : low s x ≤ low u x := by
  rw [←low_low h]
  exact bounded s (Int.emod_nonneg _ (pos u).ne')

theorem second (b s : ℕ) (N x : ℤ) :
    partner b s N (low s x) = low s (high b N-x*N) := by
  unfold partner
  apply same
  rw [show high b N-low s x*low s N-(high b N-x*N) =
    (x-low s x)*N+low s x*(N-low s N) by ring]
  have u (z : ℤ) : bits s ∣ z-low s z :=
    ⟨z/bits s,by unfold low;linarith [Int.emod_add_mul_ediv z (bits s)]⟩
  exact dvd_add (dvd_mul_of_dvd_left (u _) _) (dvd_mul_of_dvd_right (u _) _)

theorem persistent {b s u : ℕ} {N t : ℤ} (h : s≤u) (ok : shuts b s N t) : shuts b u N t := by
  apply lt_of_lt_of_le ok
  unfold load
  rw [second,second]
  exact mul_le_mul (low_le h _) (low_le h _) (Int.emod_nonneg _ (pos s).ne')
    (Int.emod_nonneg _ (pos u).ne')

theorem first_stop {b s : ℕ} {N t : ℤ} (p : 0<s) (last : ¬shuts b (s-1) N t)
    (now : shuts b s N t) (j : ℕ) : shuts b j N t ↔ s≤j := by
  constructor
  · intro h
    by_contra! lo
    exact last (persistent (by omega) h)
  exact fun u => persistent u now

theorem tiny (s : ℕ) : shuts 3 s 117 3 ↔ 2≤s := by
  apply first_stop (s:=2) (by decide)
  · unfold shuts high load partner low bits
    decide +kernel
  · unfold shuts high load partner low bits
    decide +kernel

def cap512 : ℤ := 0x1d0261d8a5619cf842cc88b68b8ac384a97f24215635d07f0c5a5f06f58c427d3a515e95594a1ddfb2cfb5a622a9edbdd29fff99ce821c53ca740e2b0f839234484a2c2e232f19d22c6940f139308ea072e2b6ddecfc2e350bb3d7d7f02746498ff7ff62f55585df00948ed6105bd3d413e80dab4e0b4cb941e09508c04a12ea93b54f4d46d39a615caca31ee2692170bdb5e166716d0e2ec49a96a3b5a2be03fd6a8215d6f35f4f6cc556d7d088c17451ae3a8fe99b6b3f
def address : ℤ := 0x101883f1bfbf0bd5f710452da27945f519d9344fc6ed8c1e3e0beff94ae98725
def modulus := 2*cap512
def closeAt (s : ℕ) (t : ℤ) := shuts 487 s modulus t

theorem cap_exact : 512*cap512=(Nat.lcmUpto 1023:ℤ) := by
  unfold cap512
  decide +kernel

theorem last_low : ¬closeAt 252 address := by
  unfold closeAt shuts high load partner low bits modulus cap512 address
  decide +kernel
theorem stop_now : closeAt 253 address := by
  unfold closeAt shuts high load partner low bits modulus cap512 address
  decide +kernel

theorem stop_price (t : ℤ) (h : bits 253 ∣ t-address) (s : ℕ) :
    closeAt s t ↔ 253≤s := by
  have rewriteAt (j : ℕ) (p : j≤253) : closeAt j t ↔ closeAt j address := by
    unfold closeAt shuts load
    rw [same (dvd_trans (pow_dvd_pow (2:ℤ) p) h)]
  apply first_stop (s:=253) (by decide)
  · exact mt (rewriteAt 252 (by decide)).mp last_low
  · exact (rewriteAt _ le_rfl).mpr stop_now

def root : ℕ := 1+2^487*0x101883f1bfbf0bd5f710452da27945f519d9344fc6ed8c1e3e0beff94ae98725

theorem root_read : 2^764 ∣ ways (512*root-1) 1023 := by
  apply (clears_iff _ _ _).mp
  unfold root
  decide +kernel

theorem only_low (x : ℕ) (ox : Odd x) (power : 2^764 ∣ ways (512*x-1) 1023) :
    x ≡ root [MOD 2^740] := by
  have lane : Lane 9 256 := ⟨by decide,by decide,by decide,by decide⟩
  have ch := (lane.change (x:=x) (y:=root)
    ⟨ox,by intro h;norm_num at h⟩ ⟨by unfold root;decide +kernel,by intro h;norm_num at h⟩).2
  apply (resolution (by decide : 2≤9) lane.cap ox (by unfold root;decide +kernel : Odd root) ch 740).mp
  exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right power root)).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right root_read x)).symm

def follows (x : ℤ) := ∃ t : ℤ,0≤t ∧ x=1+bits 487*t ∧ bits 253 ∣ t-address

theorem receive (x : ℕ) (ox : Odd x) (power : 2^764 ∣ ways (512*x-1) 1023) :
    follows x := by
  obtain ⟨j,eq⟩ := (only_low x ox power).symm.dvd
  rw [show (root:ℤ)=1+bits 487*address by unfold root bits address;push_cast,
    show ((↑((2:ℕ)^740)):ℤ)=bits 487*bits 253 by
      unfold bits;push_cast] at eq
  have form : (x:ℤ)=1+bits 487*(address+bits 253*j) := by linarith
  have posX : (1:ℤ)≤x := by exact_mod_cast ox.pos
  have ok : 0≤address+bits 253*j := by
    by_contra! neg
    have := mul_neg_of_pos_of_neg (pos 487) neg
    linarith
  exact ⟨_,ok,form,j,by ring⟩

theorem rejects {x : ℤ} (form : follows x) : ¬(x ∣ modulus) := by
  rintro ⟨y,m⟩
  obtain ⟨t,p,e,a⟩ := form
  have posX : 0<x := by rw [e];have := mul_nonneg (pos 487).le p;omega
  have posY : 0≤y := by
    by_contra! small
    have bad := mul_neg_of_pos_of_neg posX small
    have : 0<modulus := by unfold modulus cap512;decide
    omega
  have lo : 0≤low 253 t ∧ low 253 t<bits 253 :=
    ⟨Int.emod_nonneg _ (pos _).ne',Int.emod_lt_of_pos _ (pos _)⟩
  have keep : bits 253 ∣ t-low 253 t :=
    ⟨t/bits 253,by unfold low;linarith [Int.emod_add_mul_ediv t (bits 253)]⟩
  exact (not_le.mpr ((stop_price t a 253).mpr le_rfl))
    (pinch (b:=487) (by decide) lo p posY keep (by rwa [←e]))

end TwoSides
