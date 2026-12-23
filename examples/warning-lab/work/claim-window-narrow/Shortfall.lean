import Triangular

namespace Window.Narrow
open Finset Window.Block Window.Warning

-- The ambiguous pair can both have positive coefficients, positive
-- values and strict growth. Neither case uses zero-valued rows.
def Rich (k : ℕ) (a : ℕ → ℕ) :=
  (∀ i≤k, 0<a i) ∧ (∀ n, 2<series k a n) ∧ StrictMono (series k a)

def base (i : ℕ) := 2 + constantTerm 1 i

theorem add_series (k n : ℕ) (a b : ℕ → ℕ) :
    series k (fun i => a i+b i) n=series k a n+series k b n := by
  simp only [series,add_mul,sum_add_distrib]

theorem base_value (k n : ℕ) : series k base n = 2 * Window.K.ways n k + 1 := by
  unfold base
  rw [add_series,constant_sum,ordinary,series,mul_sum]

theorem large (k n : ℕ) : 2<series k base n := by
  rw [base_value]
  have := Window.K.positive n k
  omega

theorem enriched {k : ℕ} (hk : 0<k) (a : ℕ → ℕ) :
    Rich k (fun j => base j+a j) := by
  refine ⟨fun i _ => by dsimp [base];omega,fun n => ?_,?_⟩
  · rw [add_series]
    exact (large k n).trans_le (Nat.le_add_right _ _)
  · intro n m h
    rw [add_series,add_series,base_value,base_value]
    apply Nat.add_lt_add_of_lt_of_le
    · have := Lift.strict_runs k _ _ hk h
      omega
    · exact sum_le_sum fun j _ => Nat.mul_le_mul_left _ (Nat.choose_le_choose j h.le)

theorem baseline {k : ℕ} (hk : 0<k) : Rich k base := by
  simpa using enriched hk (fun _ => 0)

theorem blank {n : ℕ} (hi : 2<n) : tag n=(0,false) ↔ n%2=1 := by
  have h := true_depth (by omega : 0<n)
  constructor
  · intro e
    have a : n.trailingZeros=0 := congrArg Prod.fst e
    rw [a] at h
    exact residue h
  intro odd
  have low : n.trailingZeros=0 := by
    by_contra ne
    have d : 2 ∣ n := dvd_trans (Nat.pow_dvd_pow 2 (by omega : 1≤n.trailingZeros)) h.1
    omega
  have ne : n ≠ 2^n.log2 := by
    intro e
    cases b : n.log2 with
    | zero => rw [b,pow_zero] at e;omega
    | succ j => rw [b,pow_succ] at e;omega
  simp [tag,low,ne]

theorem baseline_reply (k n : ℕ) : tag (series k base n)=(0,false) := by
  rw [blank (large k n),base_value]
  omega

def digit {k : ℕ} (x : Fin (k+1) → Fin 2) (j : ℕ) :=
  if h : j<k+1 then (x ⟨j,h⟩).val else 0

def viewAt {k : ℕ} (q : Fin k → ℕ) (x : Fin (k+1) → Fin 2) (i : Fin k) : Fin 2 :=
  ⟨series k (digit x) (q i)%2, Nat.mod_lt _ (by decide)⟩

theorem blind {k : ℕ} (q : Fin k → ℕ) :
    ∃ a : ℕ → ℕ, (∀ i, 2 ∣ series k a (q i)) ∧ ¬(∀ j≤k, 2 ∣ a j) := by
  obtain ⟨x,y,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (viewAt q) (by
    simp only [Fintype.card_fun,Fintype.card_fin]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))
  refine ⟨fun j => digit x j+digit y j,fun i => ?_,fun d => ?_⟩
  · have same : series k (digit x) (q i)%2=series k (digit y) (q i)%2 :=
      congrArg Fin.val (congrFun eq i)
    rw [add_series]
    omega
  apply ne
  funext i
  have h := d i.val (Nat.le_of_lt_succ i.isLt)
  simp only [digit,dite_eq_left i.isLt] at h
  change 2 ∣ (x i).val+(y i).val at h
  exact Fin.ext (by omega)

-- Even if the k rows are selected after seeing the blank replies,
-- that same transcript admits an answer of each kind.
theorem indistinguishable {k : ℕ} (hk : 0<k) (q : Fin k → ℕ) :
    Rich k base ∧ Flat (series k base) ∧
    ∃ b, Rich k b ∧ ¬Flat (series k b) ∧
      ∀ i, tag (series k base (q i))=tag (series k b (q i)) := by
  obtain ⟨a,seen,unseen⟩ := blind q
  let b := fun j => base j + a j
  have good : Rich k b := enriched hk a
  have blank_at (i : Fin k) : tag (series k b (q i))=(0,false) := by
    rw [blank (good.2.1 _)]
    unfold b
    rw [add_series,base_value]
    have := seen i
    omega
  refine ⟨baseline hk,fun i j => by rw [baseline_reply,baseline_reply],
    b,good,fun flat => ?_,fun i => (baseline_reply k _).trans (blank_at i).symm⟩
  have every (n : ℕ) (_ : n≤k) : series k a n ≡ series k (constantTerm 0) n [MOD 2] := by
    have t := true_depth (show 0<series k b n from lt_trans (by decide) (good.2.1 _))
    have u := flat n (q ⟨0,hk⟩)
    rw [blank_at] at u
    rw [show (series k b n).trailingZeros=0 from u] at t
    have odd : series k b n%2=1 := residue t
    unfold b at odd
    rw [add_series,base_value] at odd
    rw [constant_sum,Nat.modEq_zero_iff_dvd]
    omega
  apply unseen
  intro j l
  have z := coefficients every j l
  simp only [constantTerm,ite_self,Nat.modEq_zero_iff_dvd] at z
  exact z

def Readable (k m : ℕ) :=
  ∃ q : Fin m → ℕ, ∃ accept : (Fin m → Tag) → Prop,
    ∀ a, Rich k a → (accept (fun i => tag (series k a (q i))) ↔ Flat (series k a))

theorem price_of_unknown {k : ℕ} (hk : 0<k) (m : ℕ) : Readable k m ↔ k<m := by
  constructor
  · rintro ⟨q,accept,correct⟩
    by_contra h
    let queries := fun i : Fin k => if l : i.val < m then q ⟨i.val,l⟩ else 0
    obtain ⟨ha,flat,b,hb,bad,agree⟩ := indistinguishable hk queries
    have eq : (fun i => tag (series k base (q i)))=(fun i => tag (series k b (q i))) := by
      funext i
      have u := agree ⟨i.val,by omega⟩
      simpa only [queries,dite_eq_left i.isLt] using u
    have yes := (correct _ ha).mpr flat
    rw [eq] at yes
    exact bad ((correct _ hb).mp yes)
  · intro enough
    refine ⟨Fin.val,fun data =>
      ∀ j : Fin m, j.val≤k → (data j).1=(data ⟨0,by omega⟩).1,?_⟩
    intro a rich
    rw [prefix_test (fun i => (by decide : 0<2).trans (rich.2.1 i))]
    exact ⟨fun f n l => f ⟨n,by omega⟩ l,fun f j l => f _ l⟩

end Window.Narrow
