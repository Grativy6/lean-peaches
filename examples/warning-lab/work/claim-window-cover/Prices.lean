import ZeroPlaces

noncomputable section
namespace Window.Cover
open Finset Window.K Window.Warning Window.Warning.Lift
open scoped Classical

def mass (D : ℕ) (s : Finset End) := ∑ a ∈ s, 2^(D-a.1)

-- Name just the relevant residue of the present reading in the hypothesis.
-- The private record alone must then recover the entire future trace.
def Given (k b y bits : ℕ) : Prop :=
  ∃ save : ℕ → Fin (2^bits), ∃ read : Fin (2^bits) → ℕ → ℕ,
    ∀ n, Slice k b y n → read (save n) = Trace k b n

theorem leaf_size (k b y : ℕ) {a : End} (ha : a ∈ atlas k b y) :
    ((rows k b y).filter (Fits a)).card = 2^(k.log2+b-a.1) := by
  let d := 2^a.1
  let t := 2^(k.log2+b-a.1)
  obtain ⟨le,h⟩ := mem_book.mp ha
  have eq : 2^(k.log2+b) = t*d := by
    rw [show t*d = 2^((k.log2+b-a.1)+a.1) from (Nat.pow_add _ _ _).symm,
        Nat.sub_add_cancel le]
  have pos : 0 < d := Nat.two_pow_pos _
  apply Eq.trans _ (card_range t)
  apply card_bij (fun n _ => n/d)
  · intro n hn
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul pos).mpr
      ((mem_rows.mp (mem_filter.mp hn).1).1.trans_eq eq))
  · intro i hi j hj same
    have ri : i%d=a.2 := (mem_filter.mp hi).2
    have rj : j%d=a.2 := (mem_filter.mp hj).2
    rw [←Nat.mod_add_div i d,←Nat.mod_add_div j d,ri,rj,same]
  · intro i hi
    let n := a.2+d*i
    have fit : n%d = a.2 := (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt h.1)
    have lt : n < 2^(k.log2+b) := by
      rw [eq,Nat.mul_comm]
      apply lt_of_lt_of_le _ (Nat.mul_le_mul_left d (show i+1 ≤ t from mem_range.mp hi))
      rw [Nat.mul_succ,Nat.add_comm]
      exact Nat.add_lt_add_right h.1 _
    refine ⟨n,mem_filter.mpr ⟨mem_rows.mpr ⟨lt,h.admits fit⟩,fit⟩,?_⟩
    have div := Nat.mod_add_div n d
    rw [fit] at div
    exact Nat.mul_left_cancel pos (Nat.add_left_cancel div)

theorem area (k b y : ℕ) (hk : 0 < k) :
    (rows k b y).card = mass (k.log2+b) (atlas k b y) := by
  calc
    _ = ∑ n ∈ rows k b y, ∑ a ∈ atlas k b y, if Fits a n then 1 else 0 := by
      rw [Finset.card_eq_sum_ones]
      apply sum_congr rfl
      intro n hn
      obtain ⟨a,ha,hf⟩ := (atlas_exact k b y hk n).mp (mem_rows.mp hn).2
      rw [sum_eq_single_of_mem a ha,ite_eq_left hf]
      intro c hc ne
      exact ite_eq_right (fun h => ne (first_unique (mem_book.mp hc).2 (mem_book.mp ha).2 h hf))
    _ = _ := by
      rw [sum_comm,mass]
      apply sum_congr rfl
      intro a ha
      rw [←sum_filter,←card_eq_sum_ones,leaf_size k b y ha]

theorem given_iff (k b y bits : ℕ) (hk : 0 < k) :
    Given k (b+1) y bits ↔ (rows k (b+1) y).card ≤ 2^bits := by
  obtain ⟨lo,hi⟩ := Binary.top k hk
  let s := rows k (b+1) y
  rw [← Fintype.card_coe s,← Fintype.card_fin (2^bits)]
  constructor
  · rintro ⟨save,read,h⟩
    apply Fintype.card_le_of_injective (fun i : s => save i.val)
    intro i j he
    obtain ⟨si,fi⟩ := mem_rows.mp i.property
    obtain ⟨sj,fj⟩ := mem_rows.mp j.property
    have t := (h i.val fi).symm.trans ((congrArg read he).trans (h j.val fj))
    have e := (trace_iff _ _ _ _ _ lo hi).mp t
    rw [Nat.mod_eq_of_lt si,Nat.mod_eq_of_lt sj] at e
    exact Subtype.ext e
  · intro size
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le size
    let r (n : ℕ) := n%2^(k.log2+(b+1))
    let code (n : ℕ) : Fin (2^bits) :=
      if e : r n ∈ s then f ⟨r n,e⟩ else ⟨0,Nat.two_pow_pos _⟩
    let g (i : s) := Trace k (b+1) i.val
    refine ⟨code,Function.extend f g (fun _ _ => 0),?_⟩
    intro n hn
    have ok : r n ∈ s :=
      mem_rows.mpr ⟨Nat.mod_lt _ (Nat.two_pow_pos _),
        stable_slice _ _ _ hk n hn _ (Nat.mod_mod _ _).symm⟩
    unfold code
    rw [dite_eq_left ok,Function.Injective.extend_apply f.injective]
    exact (trace_iff _ _ _ _ _ lo hi).mpr (Nat.mod_mod _ _)

theorem given_price (k b y bits : ℕ) (hk : 0 < k) :
    Given k (b+1) y bits ↔ mass (k.log2+(b+1)) (atlas k (b+1) y) ≤ 2^bits := by
  rw [given_iff _ _ _ _ hk,area _ _ _ hk]

theorem odd_price (k b y bits : ℕ) (hk : 0 < k) (odd : y%2=1) :
    Given k (b+1) y bits ↔ zeros (k.log2+1) k ≤ bits := by
  rw [given_iff _ _ _ _ hk,(odd_summary _ _ _ hk odd).1,Nat.pow_le_pow_iff_right (by decide : 1<2)]

theorem global_price (k b bits : ℕ) (hk : 0 < k) :
    WithPublic k (b+1) bits ↔ ∀ y, (rows k (b+1) y).card ≤ 2^bits := by
  simp_rw [←given_iff _ _ _ _ hk]
  constructor
  · rintro ⟨save,read,h⟩ y
    refine ⟨save,read (y%2^(b+1)),?_⟩
    intro n hn
    exact (congrArg (fun z => read z (save n)) (show y%2^(b+1) = snapshot k (b+1) n from hn)).trans (h n)
  · intro all
    unfold Given at all
    choose save read h using all
    exact ⟨fun n => save (snapshot k (b+1) n) n, read, fun n =>
      h _ _ (show snapshot k (b+1) n ≡ ways n k [MOD 2^(b+1)] from Nat.mod_mod _ _)⟩

end Window.Cover
