import OneLess
import TenSwaps
import TwelveSwaps

/- Retain the original generators and exact products from Independent14 and
   Exclusion14. Expose the two observations before taking parity. -/
noncomputable section
namespace Fourteen
open Polynomial Finset
set_option exponentiation.threshold 8192
set_option maxHeartbeats 3400000

theorem issue (g : J → Poly) (hg : ∀ j, Pure (g j)) (r : H → D) {a z : D} (hr : LocalFrame r a z)
    (ix : L → H) (v e : Table) (b : Back) (inv : Inverse v e b)
    (safe : ∀ j, Narrow.Fits 23 2 (entry v e b 19 19) (entry v e b j 19))
    (readings : ∀ i j, ∃ u : Dˣ, see (r (ix i)) (g j) = (u:D)*2^(v i j) ∧
        rz 26 ((u:D)^2) = 25^(e i j)) : Narrow.Collision 23 2 := by
  choose u spec using readings
  obtain ⟨x,y,ne,eq⟩ := dependent g hg hr
  have E (i : L) (a : V) :
      see (r (ix i)) (word g a) =
      ((∏ j, (u i j)^(a j):Dˣ):D) * 2^(dot (v i) a) := by
    rw [word_at _ (hr.roots _)]
    simp only [fun j => (spec i j).1,mul_pow,prod_mul_distrib,dot]
    congr 1
    rw [← prod_pow_eq_pow_sum]
    apply prod_congr rfl
    intro j _
    rw [← pow_mul]
  let Agree : V → V → Prop := fun a d =>
    (∀ i, dot (v i) a = dot (v i) d) ∧ ∀ i, unitProduct (u i) a = unitProduct (u i) d
  have start : Agree x y := by
    constructor
    · intro i
      have h := eq (ix i)
      rw [E,E] at h
      exact IsDiscreteValuationRing.unit_mul_pow_congr_pow irr2 irr2 _ _ _ _ h
    · intro i
      have h := eq (ix i)
      rw [E,E] at h
      have w := IsDiscreteValuationRing.unit_mul_pow_congr_unit irr2 _ _ _ _ h
      have z := congrArg (fun t : Dˣ => (t:D)^2) w
      change (∏ j, ((u i j:D)^(x j)))^2 = (∏ j, ((u i j:D)^(y j)))^2 at z
      simp only [← prod_pow, ← pow_mul] at z
      simpa only [unitProduct,← pow_mul,Nat.mul_comm 2] using z
  refine ⟨J,Agree,?_,?_,?_⟩
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    exact ⟨x,y,i,start,hi⟩
  · intro a d same bits
    have low : bitE a=bitE d := funext bits
    change Agree (halfE a) (halfE d)
    constructor
    · intro i
      have h := same.1 i
      rw [dot_half _ a,dot_half _ d,low] at h
      omega
    · intro i
      have h := same.2 i
      rw [unit_half _ a,unit_half _ d,low] at h
      exact unit_sq (u i) _ _ (mul_right_cancel₀ (unit_nonzero _ _) h)
  · intro a d same r
    have log (i : L) : (dot (e i) a:OneLess.E) = (dot (e i) d:OneLess.E) := by
      apply OneLess.digit
      have observed (j : J) := (spec i j).2
      rw [← OneLess.small_signature _ _ observed,← OneLess.small_signature _ _ observed,same.2 i]
    have row (j : J) : gain j*a j + entry v e b j 19*a 19 ≡ gain j*d j + entry v e b j 19*d 19 [MOD 2^23] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      have project (t : V) := congrArg OneLess.cut (recover _ _ _ inv t j)
      simp only [map_add,map_mul,map_sum,dotR,map_natCast] at project
      rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,←project,←project]
      apply sum_congr rfl
      intro t _
      simp only [same.1 t,log t]
    let j : J := if r=19 then 0 else r
    have diff : j≠19 := by unfold j;split <;> first | decide | assumption
    refine ⟨j,19,_,_,?_,safe j,?_,?_⟩
    · by_cases h : r=19 <;> simp [j,h]
    · simpa [gain] using row 19
    · simpa [gain,diff] using row j


set_option exponentiation.threshold 8192
open Polynomial

private theorem pick_local (n : ℤ) (m : ℕ) (pos : 0 < m) :
    ∃ a : Fin m, n ≡ (a.val:ℤ) [ZMOD (m:ℤ)] := by
  have h : (0:ℤ) < m := by exact_mod_cast pos
  have lo := Int.emod_nonneg n h.ne'
  have hi := Int.emod_lt_of_pos n h
  refine ⟨⟨(n%m).toNat,by omega⟩,?_⟩
  change n % (m:ℤ) = ((n%m).toNat:ℤ) % m
  rw [Int.toNat_of_nonneg lo,Int.emod_emod]

-- The twentieth column is supplied by the hypothetical large solution.
theorem extract_table (n : ℤ) (e : ℕ) (he : 4109 ≤ e) (h : f n = 42567525 * 2^e) : Narrow.Collision 23 2 := by
  have big : (2:ℤ)^(4097+12) ∣ f n := by rw [h]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ he) _
  obtain ⟨i,hi⟩ := matches_seed n 4097 (by decide) seed
    (by decide +kernel) (by decide +kernel) big
  obtain ⟨a,ha⟩ := pick_local n 243 (by decide)
  obtain ⟨b,hb⟩ := pick_local n 25 (by decide)
  obtain ⟨c,hc⟩ := pick_local n 49 (by decide)
  obtain ⟨d,hd⟩ := pick_local n 11 (by decide)
  obtain ⟨l,hl⟩ := pick_local n 13 (by decide)
  obtain ⟨g,pg,eg⟩ := make_generator n _ _ _ _ _ e _ _ _ _ _ h
    (corr3 a) (corr5 b) (corr7 c) (corr11 d) (corr13 l) ha hb hc hd hl
  let G : J → Poly := fun j =>
    if w : j.val < 19 then (fixed ⟨j.val,w⟩).u else g
  have hg (j : J) : Pure (G j) := by
    unfold G
    split
    · exact pure_fixed _
    · exact pg
  obtain ⟨r,w₀,s₀,hr,rep⟩ := local_frame
  let x := lastLine i (sub3 a) (sub5 b) (sub7 c) d l
  apply issue G hg r hr (elsewhere i) (vals i x) (exps i x) (back i)
      (reduced i x (last_entry i (sub3 a) (sub5 b) (sub7 c) d l))
  · exact OneLess.actual i (sub3 a) (sub5 b) (sub7 c) d l
  intro k j
  let z := r (elsewhere i k)
  have hz := hr.roots (elsewhere i k)
  have pin := rep (elsewhere i k)
  suffices obs : Sees (see z (G j)) (line i x j k).v (line i x j k).e by
    obtain ⟨u,hv,he⟩ := obs
    exact ⟨u,hv,OneLess.reduce_reading _ _ he⟩
  unfold G line
  split
  · rename_i w
    let p : K := ⟨j.val,w⟩
    exact local_cert _ _ _ (ev_residue (fixed p).u _ _ pin) (fixed_good p _)
  · obtain ⟨y,hy,ey⟩ := divide_42567525 n i k z hi pin
    have doty := local_cert y _ _ ey (base_good i k)
    have co (p : Fin 45) := local_cert _ _ _ (ev_residue (corr p).u _ _ pin)
      (corr_good p (elsewhere i k))
    have gx : see z g = y*see z (corr (a9 (sub3 a))).u*see z (corr (a5 (sub5 b))).u*
        see z (corr (a7 (sub7 c))).u*see z (corr (a11 d)).u*see z (corr (a13 l)).u := by
      apply mul_left_cancel₀ (show (42567525:D) ≠ 0 by norm_num)
      rw [eg z hz,←hy]
      ring
    rw [gx]
    exact sees_mul (sees_mul (sees_mul (sees_mul (sees_mul doty (co (a9 (sub3 a)))) (co (a5 (sub5 b)))) (co (a7 (sub7 c)))) (co (a11 d))) (co (a13 l))

end Fourteen
