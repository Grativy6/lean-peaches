import Buckets
namespace Window.Missing
open Finset Window.K Window.Warning Window.Samples

-- A class that passes a deeper count check must pass the common-divisor
-- test on its first two samples. The converse is not needed here.
def keep (k p s d r : ℕ) : Bool :=
  let a := (along r k).2
  let b := (along (r+stride p s) k).2
  decide (Nat.gcd (2^d) (b-a) ∣ a)

def first (k p s d : ℕ) :=
  (List.range (stride p s)).filter (keep k p s d)

variable {k p s d r t n L N D : ℕ}

theorem must_keep (hi : k<2*2^p) (afford : d≤2*s+2)
    (ok : 2^d ∣ ways n k) : keep k p s d (n%stride p s)=true := by
  let a := n%stride p s
  let u := n/stride p s
  have h := two_readings p s k a u hi
  rw [show a+stride p s*u=n from Nat.mod_add_div _ _] at h
  have t := (h.dvd_iff (Nat.pow_dvd_pow _ afford)).mpr ok
  have g := Nat.gcd_dvd_left (2^d) (Window.Samples.slope k a (stride p s))
  have b := Nat.gcd_dvd_right (2^d) (Window.Samples.slope k a (stride p s))
  have e := (Nat.dvd_add_left (dvd_mul_of_dvd_right b u)).mp (dvd_trans g t)
  simp only [keep,along_exact,decide_eq_true_eq]
  exact e

theorem listed (hi : k<2*2^p) (afford : d≤2*s+2) (ok : 2^d ∣ ways n k) :
    n%stride p s ∈ first k p s d :=
  List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),must_keep hi afford ok⟩

def narrow (k p s d b j : ℕ) (old : List ℕ) :=
  (old.flatMap (fun r => (List.range (2^j)).map (fun i => r+stride p b*i))).filter
    (keep k p s d)

theorem still_listed {old : List ℕ} {b j : ℕ} (eq : b+j=s)
    (hi : k<2*2^p) (afford : d≤2*s+2) (prev : n%stride p b ∈ old)
    (ok : 2^d ∣ ways n k) : n%stride p s ∈ narrow k p s d b j old := by
  refine List.mem_filter.mpr ⟨?_,must_keep hi afford ok⟩
  refine List.mem_flatMap.mpr ⟨_,prev,List.mem_map.mpr ⟨n/stride p b%2^j,
    List.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),?_⟩⟩
  have a := Nat.mod_add_div (n%(stride p b*2^j)) (stride p b)
  rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at a
  have g : stride p b*2^j=stride p s := by
    unfold stride
    rw [←pow_add,Nat.add_assoc,eq]
  rwa [g] at a

theorem inside {xs : List ℕ}
    (cover : ∀ n, 2^d ∣ ways n k → n%2^t ∈ xs) (low : L≤t)
    (enough : d≤D) (N : ℕ) :
    support k L D N ⊆ (xs.map (fun i => i%2^L)).toFinset := by
  intro i h
  obtain ⟨x,_,ok,rfl⟩ := support_iff.mp h
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,
    cover x (dvd_trans (Nat.pow_dvd_pow _ enough) ok),
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ low)⟩)

end Window.Missing
