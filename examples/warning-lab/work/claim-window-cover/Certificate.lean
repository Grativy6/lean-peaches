import Prices

/- A finite certificate supplies a list of binary endings and one rejected
   integer per ending. For each integer in one period, the certificate
   compares the predicted answer with the actual count. The checker lifts
   this finite observation to all naturals and proves minimality. -/
namespace Window.Cover
open Finset Window.K Window.Warning

def accepts (xs : List End) (n : ℕ) : Bool :=
  xs.any fun a => n % 2^a.1 == a.2

def test (k b y : ℕ) (xs : List End) (n : ℕ) : Bool :=
  accepts xs n == (y % 2^b == (along n k).2 % 2^b)

def rejects (D : ℕ) (xs : List End) (w : End → ℕ) : Bool :=
  xs.all fun a =>
    decide (a.1 ≤ D ∧ a.2 < 2^a.1 ∧ 0 < a.1) &&
    (a.2 % 2^(a.1-1) == w a % 2^(a.1-1)) && !accepts xs (w a)

theorem accepts_iff (xs : List End) (n : ℕ) :
    accepts xs n = true ↔ ∃ a ∈ xs.toFinset, Fits a n := by
  simp [accepts,List.any_eq_true,Fits]

theorem test_iff (k b y : ℕ) (xs : List End) (n : ℕ) :
    test k b y xs n = true ↔ (Slice k b y n ↔ ∃ a ∈ xs.toFinset, Fits a n) := by
  rw [←accepts_iff,test,along_exact,Slice,Nat.ModEq]
  rw [beq_iff_eq,Bool.eq_iff_iff,beq_iff_eq]
  exact iff_comm

theorem read_rejects {D : ℕ} {xs : List End} {w : End → ℕ} (ok : rejects D xs w = true)
    {a : End} (ha : a ∈ xs.toFinset) : a.1 ≤ D ∧ a.2 < 2^a.1 ∧ 0 < a.1 ∧
      a.2 ≡ w a [MOD 2^(a.1-1)] ∧ accepts xs (w a) = false := by
  have h := (List.all_eq_true.mp ok) a (List.mem_toFinset.mp ha)
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true'] at h
  exact ⟨h.1.1.1,h.1.1.2.1,h.1.1.2.2,h.1.2,h.2⟩

theorem list_exact {k b y : ℕ} {xs : List End} {w : End → ℕ} (hk : 0 < k)
    (ok : rejects (k.log2+b) xs w = true)
    (read : ∀ i : Fin (2^(k.log2+b)), test k b y xs i.val = true) :
    Exact (Slice k b y) xs.toFinset := by
  intro n
  let D := k.log2+b
  let t := n%2^D
  have same : n ≡ t [MOD 2^D] := (Nat.mod_mod _ _).symm
  have h := (test_iff _ _ _ _ _).mp (read ⟨t,Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
  have eq : Slice k b y n ↔ Slice k b y t :=
    ⟨fun a => stable_slice _ _ _ hk n a t same,fun a => stable_slice _ _ _ hk t a n same.symm⟩
  rw [eq,h]
  apply exists_congr
  intro a
  apply and_congr_right
  intro ha
  have p : n%2^a.1 = t%2^a.1 :=
    same.of_dvd (Nat.pow_dvd_pow _ (read_rejects ok ha).1)
  change t%2^a.1 = _ ↔ n%2^a.1 = _
  rw [p]

theorem check_list {k b y : ℕ} {xs : List End} {w : End → ℕ} (hk : 0 < k)
    (ok : rejects (k.log2+b) xs w = true)
    (read : ∀ i : Fin (2^(k.log2+b)), test k b y xs i.val = true) :
    atlas k b y = xs.toFinset := by
  have spec := list_exact hk ok read
  have sound {a : End} (ha : a ∈ xs.toFinset) : a ∈ atlas k b y := by
    obtain ⟨cap,small,pos,same,bad⟩ := read_rejects ok ha
    refine mem_book.mpr ⟨cap,small,?_,?_⟩
    · intro z hz
      exact (spec _).mpr ⟨a,ha,Eq.trans hz.symm (Nat.mod_eq_of_lt small)⟩
    · intro d lt h
      have ew := h (w a) (same.of_dvd (Nat.pow_dvd_pow _ (show d ≤ a.1-1 by omega)))
      have e := (accepts_iff _ _).mpr ((spec _).mp ew)
      simp [bad] at e
  ext a
  refine ⟨fun ha => ?_,sound⟩
  have fa := (mem_book.mp ha).2
  obtain ⟨c,hc,fit⟩ := (spec a.2).mp fa.holds
  have e := first_unique fa (mem_book.mp (sound hc)).2
    (show Fits a a.2 from Nat.mod_eq_of_lt fa.1) fit
  rwa [e]

end Window.Cover
