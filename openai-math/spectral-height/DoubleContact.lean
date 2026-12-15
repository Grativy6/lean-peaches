import examples.spectral.Contact

/-! What two ordered layers can hide. Work in a length-two quotient R.
The reduction lands in a domain O. No assumption that R is a domain.
The application to Fontaine's ring is in the chapter README. -/

namespace Workshop.DoubleContact
open Peaches.Contact

variable {A R O : Type*} [CommRing A] [CommRing R] [CommRing O] [IsDomain O]

structure Jet (R O : Type*) [CommRing R] [CommRing O] where
  z : R
  red : R →+* O
  onto : Function.Surjective red
  ker : ∀ x, red x = 0 ↔ z ∣ x
  ann : ∀ x, z * x = 0 ↔ red x = 0

variable (J : Jet R O)
omit [IsDomain O] in
theorem red_zero : J.red J.z = 0 := (J.ker _).mpr (dvd_refl _)

omit [IsDomain O] in
theorem sq_zero : J.z ^ 2 = 0 := by
  rw [sq]
  exact (J.ann _).mpr (red_zero J)

omit [IsDomain O] in
/-- The crucial contact in the quotient, before passing to layer values.
The unit test on the remaining factor is supplied in the application. -/
theorem jet_contact (p : ℕ) (n : ℕ)
    (unit : IsUnit (1 - (p:R)^(n+1))) :
    ∃ u : Rˣ, (p:R) - (p - J.z)^(n+2) = p * (u : R) := by
  have e (k : ℕ) : ((p:R) - J.z)^(k+1) =
      (p:R)^(k+1) - ((k:R)+1) * p^k * J.z := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ _ (k+1), ih, Nat.cast_succ, pow_succ _ (k+1), pow_succ]
      linear_combination ((k:R)+1) * (p:R)^k * sq_zero J
  let f := ((n:R)+2) * (p:R)^n * J.z
  have nil : IsNilpotent f := by
    refine ⟨2, ?_⟩
    rw [show f = _ * J.z from rfl, mul_pow, sq_zero J, mul_zero]
  have uf : IsUnit (1 - (p:R)^(n+1) + f) := nil.isUnit_add_left_of_commute unit (Commute.all _ _)
  obtain ⟨u,hu⟩ := uf
  refine ⟨u, ?_⟩
  rw [hu, e (n+1), Nat.cast_succ]
  dsimp [f]
  ring

/-- A nonzero reduction makes multiplication injective at zero. -/
theorem regular {x : R} (h : J.red x ≠ 0) {a : R} (e : x*a = 0) : a = 0 := by
  have kill (y : R) (t : x*y = 0) : J.red y = 0 := by
    have q := congrArg J.red t
    rw [map_mul,map_zero] at q
    exact (mul_eq_zero.mp q).resolve_left h
  obtain ⟨b,hb⟩ := (J.ker a).mp (kill a e)
  rw [hb]
  apply (J.ann _).mpr
  have h0 : J.red (x * b) = 0 := (J.ann _).mp (by rw [mul_left_comm, ← hb, e])
  rw [map_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_left h

/-- Intersection of earlier kernel powers. Only regularity is needed.
The quotient R can contain a nonzero square-zero element. -/
theorem kernel_product (e : ℕ → A →+* R) (g : ℕ → A)
    (ker : ∀ i x, e i x = 0 ↔ g i ∣ x)
    (sep : ∀ i j, i < j → J.red (e j (g i)) ≠ 0)
    (r : ℕ) (x : A) :
    (∀ i < r, e i x = 0) ↔ (∏ i ∈ Finset.range r, g i) ∣ x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ]
    constructor
    · intro h
      obtain ⟨b,hb⟩ := ih.mp (fun i hi => h i (by omega))
      have hh := h r (by omega)
      rw [hb, map_mul, map_prod] at hh
      have nz : J.red (∏ i ∈ Finset.range r, e r (g i)) ≠ 0 := by
        rw [map_prod]
        exact Finset.prod_ne_zero_iff.mpr fun i hi => sep _ _ (Finset.mem_range.mp hi)
      obtain ⟨c,hc⟩ := (ker r b).mp (regular J nz hh)
      exact ⟨c, by rw [hb,hc,mul_assoc]⟩
    · intro h i hi
      apply (ker i x).mpr
      apply dvd_trans _ h
      by_cases eq : i = r
      · subst i
        exact dvd_mul_left _ _
      · exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem g (Finset.mem_range.mpr (by omega))) _

/-- The earlier kernels have been aligned by a single column shear F.
For two full layers at each prior slot, g i is ξᵢ² and q = p².
The same identity applies to one earlier layer with g i = ξᵢ and q = p. -/
theorem image (e : ℕ → A →+* R) (g : ℕ → A) (q : ℕ)
    (onto : ∀ i, Function.Surjective (e i))
    (ker : ∀ i a, e i a = 0 ↔ g i ∣ a)
    (sep : ∀ i j, i < j → J.red (e j (g i)) ≠ 0)
    (touch : ∀ i j, i < j → ∃ u : Rˣ, e j (g i) = q * (u : R))
    (r j : ℕ) (hr : r ≤ j) (F : A) (δ y : R) :
    (∃ a b : A, (∀ i < r, e i a + e i F * e i b = 0) ∧
       e j a + (e j F + δ) * e j b = y) ↔
    ∃ v w : R, (q : R)^r * v + δ*w = y := by
  obtain ⟨u,hu⟩ := product_contact e g q touch r j hr
  constructor
  · rintro ⟨a,b,ha,hb⟩
    obtain ⟨c,hc⟩ := (kernel_product J e g ker sep r (a + F*b)).mp
      (fun i hi => by rw [map_add,map_mul,ha i hi])
    refine ⟨↑u * e j c, e j b, ?_⟩
    have h := congrArg (e j) hc
    rw [map_add,map_mul,map_mul,hu] at h
    linear_combination hb - h
  · rintro ⟨v,w,hw⟩
    obtain ⟨c,hc⟩ := onto j (↑u⁻¹ * v)
    obtain ⟨b,hb⟩ := onto j w
    refine ⟨(∏ i ∈ Finset.range r, g i) * c - F*b, b, ?_, ?_⟩
    · intro i hi
      rw [← map_mul, ← map_add, sub_add_cancel]
      exact (kernel_product J e g ker sep r _).mpr (dvd_mul_right _ _) i hi
    · rw [map_sub,map_mul,map_mul,hu,hc,hb,← mul_assoc, mul_assoc ((q : R)^r),
          Units.mul_inv,mul_one]
      linear_combination hw

/-- Describe two successive layers in the quotient, only looking at
the second after the first has vanished. -/
def layers (P : R → Prop) (a b : R) : Prop :=
  (∀ y : O, (∃ v, P v ∧ J.red v = y) ↔ J.red a ∣ y) ∧
  (∀ y : O, (∃ v, P (J.z * v) ∧ J.red v = y) ↔ J.red b ∣ y)

theorem principal (a : R) (ha : J.red a ≠ 0) :
    layers J (fun x => a ∣ x) a a := by
  constructor
  · intro y
    constructor
    · rintro ⟨v,⟨t,rfl⟩,rfl⟩
      rw [map_mul]
      exact dvd_mul_right _ _
    · rintro ⟨w,rfl⟩
      obtain ⟨v,hv⟩ := J.onto w
      exact ⟨a*v,dvd_mul_right _ _,by rw [map_mul,hv]⟩
  · intro y
    constructor
    · rintro ⟨v,⟨t,ht⟩,rfl⟩
      have h0 := congrArg J.red ht
      rw [map_mul,red_zero,zero_mul,map_mul] at h0
      obtain ⟨u,hu⟩ := (J.ker t).mp ((mul_eq_zero.mp h0.symm).resolve_left ha)
      have h1 : J.red (v-a*u) = 0 := (J.ann _).mp (by
        rw [mul_sub,ht,hu,mul_left_comm a,sub_self])
      rw [map_sub,map_mul] at h1
      exact ⟨_,sub_eq_zero.mp h1⟩
    · rintro ⟨w,rfl⟩
      obtain ⟨v,hv⟩ := J.onto w
      exact ⟨a*v,⟨J.z*v,by ring⟩,by rw [map_mul,hv]⟩

/-- Full output ideal generated by a and a last-order correction z*b,
where b divides a. This is how one can hide even the first of the two
last readings. -/
theorem tail (a b : R) (ha : J.red a ≠ 0) (hb : b ∣ a) :
    layers J (fun x => ∃ v w, a*v + J.z*b*w = x) a b := by
  constructor
  · intro y
    constructor
    · rintro ⟨x,⟨v,w,rfl⟩,rfl⟩
      exact ⟨J.red v, by simp [red_zero]⟩
    · rintro ⟨u,rfl⟩
      obtain ⟨v,hv⟩ := J.onto u
      exact ⟨a*v,⟨v,0,by ring⟩,by rw [map_mul,hv]⟩
  · intro y
    constructor
    · rintro ⟨x,⟨v,w,h⟩,rfl⟩
      have h0 : J.red a * J.red v = 0 := by
        simpa [red_zero] using congrArg J.red h
      obtain ⟨t,ht⟩ := (J.ker v).mp ((mul_eq_zero.mp h0).resolve_left ha)
      have eq : J.red (x - (a*t+b*w)) = 0 := (J.ann _).mp (by
        rw [mul_sub,← h,ht]
        ring)
      rw [map_sub,map_add,map_mul,map_mul] at eq
      rw [sub_eq_zero.mp eq]
      exact dvd_add (dvd_mul_of_dvd_left (map_dvd J.red hb) _) (dvd_mul_right _ _)
    · rintro ⟨u,rfl⟩
      obtain ⟨v,hv⟩ := J.onto u
      exact ⟨b*v,⟨0,v,by ring⟩,by rw [map_mul,hv]⟩

omit [IsDomain O] in
/-- Cancel the part of the displacement already in the first ideal.
The residual factor can carry a unit. -/
theorem trim (a b w y : R) (u : Rˣ) :
    (∃ v t : R, a*v + (a*w + b*↑u)*t = y) ↔
    (∃ v t : R, a*v + b*t = y) := by
  constructor
  · rintro ⟨v,t,rfl⟩
    exact ⟨v + w*t, ↑u*t, by ring⟩
  · rintro ⟨v,t,rfl⟩
    refine ⟨v - w*(↑u⁻¹*t), ↑u⁻¹*t, ?_⟩
    have inv : (u : R) * ↑u⁻¹ = 1 := Units.mul_inv _
    linear_combination (b*t) * inv

/-- A truncated displacement of depth d is seen twice when the accumulated
order is r. The output ideals are equal on the two layers. -/
theorem rational (p r d : ℕ) (u : Rˣ) (hp : (p : O) ≠ 0) :
    layers J (fun y => ∃ v w : R, (p:R)^r*v + ((p:R)^d * ↑u)*w = y)
      ((p:R)^min r d) ((p:R)^min r d) := by
  have ev : J.red ((p:R)^min r d) ≠ 0 := by simpa using pow_ne_zero (min r d) hp
  have eq : (fun y => ∃ v w : R, (p:R)^r*v + ((p:R)^d * ↑u)*w = y) =
      (fun y => (p:R)^min r d ∣ y) := funext fun y => propext (tilted p r d u y)
  rw [eq]
  exact principal J _ ev

/-- At accumulated order n+1, a correction in the last layer decreases
only its output exponent. -/
theorem final_only (p n : ℕ) (u : Rˣ) (w : R) (hp : (p : O) ≠ 0) :
    layers J (fun y => ∃ v t : R, (p:R)^(n+1)*v +
      ((p:R)^(n+1)*w + (J.z*(p:R)^n)*↑u)*t = y)
      ((p:R)^(n+1)) ((p:R)^n) := by
  have h := funext fun y => propext (trim ((p:R)^(n+1)) (J.z*(p:R)^n) w y u)
  rw [h]
  exact tail J _ _ (by simpa using pow_ne_zero (n+1) hp) (pow_dvd_pow _ (by omega))

/-- With any earlier layer absent this correction is invisible. -/
theorem earlier_missing (p n r : ℕ) (le : r ≤ n) (u : Rˣ) (w : R) (hp : (p : O) ≠ 0) :
    layers J (fun y => ∃ v t : R, (p:R)^r*v +
      ((p:R)^(n+1)*w + (J.z*(p:R)^n)*↑u)*t = y) ((p:R)^r) ((p:R)^r) := by
  have dv : (p:R)^r ∣ (p:R)^(n+1)*w + (J.z*(p:R)^n)*↑u :=
    dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ le) _) _)
  have eq : (fun y => ∃ v t : R, (p:R)^r*v +
      ((p:R)^(n+1)*w + (J.z*(p:R)^n)*↑u)*t = y) = (fun y => (p:R)^r ∣ y) := by
    funext y
    apply propext
    constructor
    · rintro ⟨v,t,rfl⟩
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left dv _)
    · rintro ⟨v,rfl⟩
      exact ⟨v,0,by ring⟩
  rw [eq]
  exact principal J _ (by simpa using pow_ne_zero r hp)

/-- Bounds on the earlier layer count separate whole-slot loss
from the loss of just the top layer in one earlier slot. -/
theorem depths (k r : ℕ) (hk : 0 < k) :
    (r < k → min (2*r) (2*(k-1)) = 2*r) ∧
    2*(2*k) - 2*min (2*k) (2*(k-1)) = 4 ∧
    (r < 2*k → r ≤ 2*k-1) ∧ 2*k - (2*k-1) = 1 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    exact min_eq_left (by omega)
  · omega
  · omega
  · omega

/-- The two approximate quadratic roots and the Eisenstein coefficients.
Hensel lifting and the irreducibility criterion are used in the note. -/
def quad (x : ℤ) := x^2 + 272*x - 18

theorem residues : quad (-1) = -17^2 ∧ quad 18 = 18*17^2 ∧
    (2*(-1)+272 : ℤ) % 17 ≠ 0 ∧ (2*18+272 : ℤ) % 17 ≠ 0 ∧
    2 ∣ (272:ℤ) ∧ 2 ∣ (18:ℤ) ∧ ¬ 4 ∣ (18:ℤ) := by decide

/-- Exponentiating a first-order correction in any square-zero ring.
For the algebraic lift use this in the ring with p inverted. -/
theorem lift_power {S : Type*} [CommRing S] (x t z : S) (hz : z^2 = 0) (n : ℕ) :
    (x + z*t)^(n+1) = x^(n+1) + ((n:S)+1)*x^n*z*t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ (n+1), ih, Nat.cast_succ, pow_succ _ (n+1), pow_succ]
    linear_combination ((n:S)+1) * x^n * t^2 * hz

/-- Reuse interpolation at doubled order. The residue is taken modulo the
square of a kernel generator. -/
theorem double_shear (e : ℕ → A →+* R) (z : ℕ → A) (p k : ℕ)
    (onto : ∀ i, Function.Surjective (e i))
    (vanish : ∀ i, e i (z i ^ 2) = 0)
    (touch : ∀ i j, i < j → ∃ u : Rˣ, e j (z i) = p * (u : R))
    (x : A) (b : ℕ → R) :
    ∃ F : A, ∀ i ≤ k, e i F = e i x + (p:R)^(2*k)*b i := by
  have contact (i j : ℕ) (hi : i < j) :
      ∃ u : Rˣ, e j (z i ^ 2) = ((p^2:ℕ):R)*↑u := by
    obtain ⟨u,hu⟩ := touch i j hi
    exact ⟨u^2, by simp [hu,mul_pow]⟩
  obtain ⟨f,hf⟩ := interpolate e (fun i => z i ^ 2) (p^2) onto vanish contact k b
  exact ⟨x+f,fun i hi => by rw [map_add,hf i hi,Nat.cast_pow,pow_mul]⟩

/-- Integer scores for three consecutive slots, normalized at the last one.
The three digits are numbers of consecutive layers, starting at layer zero. -/
def joint (a b c : ℕ) := 17*a*b + (a+b)*c
def signScore (a b c : ℕ) := 17*a*b + min (a+b) 2*c
def liftScore (a b c : ℕ) := 17*a*b + (a+b)*min c 1 + min (a+b) 3*(c-1)

theorem panels :
    (∀ a b c : Fin 3,
      (joint a.val b.val c.val ≠ signScore a.val b.val c.val ↔
         2 < a.val+b.val ∧ 0 < c.val) ∧
      (joint a.val b.val c.val ≠ liftScore a.val b.val c.val ↔
         a.val=2 ∧ b.val=2 ∧ c.val=2)) ∧
    joint 2 2 2 = 76 ∧ signScore 2 2 2 = 72 ∧ liftScore 2 2 2 = 75 := by
  decide +kernel

open Lean in
run_cmd do
  let claims := [``red_zero, ``sq_zero, ``jet_contact, ``regular, ``kernel_product,
    ``image, ``principal, ``tail, ``trim, ``rational, ``final_only, ``earlier_missing,
    ``depths, ``residues, ``lift_power, ``double_shear, ``panels, ``Peaches.Contact.interpolate]
  for c in claims do
    let deps ← collectAxioms c
    for ax in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{c} relies on {ax}"
    logInfo m!"{c} | {deps}"
  logInfo m!"{claims.length} declarations checked."

end Workshop.DoubleContact
