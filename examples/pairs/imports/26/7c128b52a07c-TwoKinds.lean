import AdmitMore
import Through64
import StripesToHits

namespace Ticket
open Window.Roots Window.FiniteHits Window.Settling Window.Warning Window.K
open Window.Derivative Window.Missing Window.Shorter Finset

variable {k b g x y : ℕ}

def prog (t : ℕ) := 1082027908414798+2^53*t
def miss (k x : ℕ) := admitRow k x ∧ ¬ Extra x k
def firstPage (k : ℕ) := ∀ n : ℕ, n.log2 < 32770 → Extra n k → n=2*k+1
def earlier (k : ℕ) := ∀ n : ℕ, n.log2 < start k → Extra n k → n=2*k+1
def twoKinds (k b : ℕ) (P : ℕ → Prop) :=
  ∀ s f : Finset ℕ, (∀ n∈s, P n ∧ Extra n k) → (∀ n∈f, miss k n) →
    s.card+f.card ≤ b

/- The two inputs used by the second proof. Neither postulates distinct
   rows have distinct labels. -/
def readings (k b : ℕ) :=
  ∃ (codes : Finset ℕ) (label : ℕ → ℕ), codes.card≤b ∧
    (∀ x, admitRow k x → label x ∈ codes) ∧
    ∀ x y, admitRow k x → admitRow k y → x<y → label x=label y →
      ∃ a : ℕ, (8*k+17)*x.log2 ≤ 10*a ∧ 2^a ∣ y-x

def evaluations (k : ℕ) :=
  ∀ x y t : ℕ, 0<x → x<y → start k≤x.log2 → 2≤t →
  ∃ H : ℕ, 3*(4*k*t)+H+2 ≤ t*x.log2 ∧
    ∃ (j : ℕ) (w : ℤ), j≤t ∧ w≠0 ∧
      w.natAbs < 2^(4*k*t*(x.log2+3)+H+(y.log2+1)+1) ∧
      ∀ D : ℤ, D ∣ (ways y k:ℤ) → D ∣ ((x:ℤ)-y)^(6*t-j) → D ∣ w

def dataAt (k b : ℕ) := readings k b ∧ evaluations k
def panel (k : ℕ) := k%2=0 → firstPage k ∧ dataAt k (total k)

theorem observations (hk : 16≤k) (room : (places k).card≤b) : readings k b := by
  refine ⟨locations k (first k),fun x => x%2^(first k),?_,?_,?_⟩
  · rwa [(distinct_iff k (first k)).mpr le_rfl]
  · intro x hx
    obtain ⟨r,mem,_,_,u,eq⟩ := show_root hk hx
    exact mem_image.mpr ⟨r,mem,(trim u eq).symm⟩
  · intro x y hx hy lt same
    obtain ⟨r,rmem,i,lo,u,xr⟩ := show_root hk hx
    obtain ⟨s,smem,j,hi,v,ys⟩ := show_root hk hy
    have eq := (trim u xr).symm.trans (same.trans (trim v ys))
    have inj := card_image_iff.mp ((distinct_iff k (first k)).mpr le_rfl)
    have id : r=s := inj rmem smem eq
    subst s
    refine ⟨min i j,?_,(Nat.modEq_iff_dvd' lt.le).mp ?_⟩
    · have ex : x≠0 := by
        intro ez
        have p := hx.1
        rw [ez] at p
        change start k≤0 at p
        unfold start at p
        omega
      have xy := (Nat.le_log2 (by omega : y≠0)).mpr ((Nat.log2_self_le ex).trans lt.le)
      have m := Nat.mul_le_mul_left (8*k+17) xy
      omega
    · exact (trim (min_le_left _ _) xr).trans (trim (min_le_right _ _) ys).symm

theorem evaluate (hk : 16≤k) : evaluations k := by
  intro x y t px _hx large ht
  obtain ⟨A,B,p,q,ne,diag⟩ := scaled_pair hk t
  obtain ⟨j,hj,w⟩ := nonzero_value (y:=y) hk ht px large p q ne diag
  have pay := overhead ht large
  refine ⟨bits k t,?_,j,_,hj,w,(value_size p q x y j px).trans_lt
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)),?_⟩
  · unfold Window.Shorter.width at pay
    omega
  · intro D paid near
    apply value_divides diag x y j _ near
    rw [cleared_at]
    exact dvd_mul_of_dvd_right paid _

set_option exponentiation.threshold 32770 in
theorem small_inputs (hk : 16≤k) (sm : k≤64) : panel k := by
  intro e
  refine ⟨?_,observations hk ((every_even hk sm e).count.equal (by omega)).le,evaluate hk⟩
  intro n h hit
  have lt := (power_iff _ _).mp hit
  exact (prefix_all hk sm ((Nat.log2_lt (by omega : n≠0)).mp h)).mp hit

theorem prog_facts (t : ℕ) : 33554432≤prog t ∧ (places (prog t)).card+4≤prog t := by
  constructor
  · unfold prog
    omega
  · apply Stripes.four_missing_class
    unfold prog
    rw [Nat.add_mul_mod_self_left]
    decide

theorem stripe_inputs (t : ℕ) : dataAt (prog t) (prog t - 4) := by
  obtain ⟨p,q⟩ := prog_facts t
  exact ⟨observations (by omega) (by omega),evaluate (by omega)⟩

theorem combined (hk : 16≤k) (room : (places k).card≤b) :
    twoKinds k b (fun n => start k≤n.log2) := by
  intro s f hi no
  have dis : Disjoint s f := disjoint_left.mpr fun n h g => (no n g).2 (hi n h).2
  rw [←card_union_of_disjoint dis]
  apply (seats hk _ _).trans room
  intro n m
  rcases mem_union.mp m with p|p
  · exact old_rows hk (hit_is_rare hk (hi _ p).1 (hi _ p).2)
  · exact (no _ p).1

theorem whole (hk : 16≤k) (room : (places k).card≤b) (early : Ticket.earlier k) :
    twoKinds k (b+1) (fun _ => True) := by
  intro s f hi no
  have t : (s.erase (2*k+1)).card+f.card≤b := by
    refine combined hk room _ f ?_ no
    intro n m
    obtain ⟨ne,mem⟩ := mem_erase.mp m
    have h := (hi _ mem).2
    exact ⟨le_of_not_gt fun lo => ne (early _ lo h),h⟩
  by_cases he : 2*k+1∈s
  · rw [card_erase_of_mem he] at t;omega
  · rw [erase_eq_of_notMem he] at t;omega

theorem even (hk : 16≤k) (sm : k≤64) (e : k%2=0) :
    twoKinds k (ceiling k) (fun _ => True) := by
  rw [ceiling,ite_eq_left e]
  refine whole hk ((every_even hk sm e).count.equal (by omega)).le ?_
  intro n h hit
  by_contra ne
  exact h.not_ge (beyond_center hk sm hit ne).1

theorem striped (t : ℕ) :
    twoKinds (prog t) (prog t - 4) (fun n => start (prog t)≤n.log2) := by
  obtain ⟨h,q⟩ := prog_facts t
  exact combined (by omega) (by omega)

theorem striped_all (t : ℕ) (h : Ticket.earlier (prog t)) :
    twoKinds (prog t) (prog t - 4 + 1) (fun _ => True) := by
  obtain ⟨a,q⟩ := prog_facts t
  exact whole (by omega) (by omega) h

end Ticket
