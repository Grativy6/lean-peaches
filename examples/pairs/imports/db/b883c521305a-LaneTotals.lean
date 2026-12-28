import Examples

namespace Window.Drift
open Window.K Window.Warning Window.Samples Window.Settling Window.Derivative Window.Missing Finset

-- Group ordinary rows by a short ending. The affine congruence solver
-- fixes some additional digits inside each occupied class. The rest vary.
def lane (k p s d r : ℕ) := (route k p s r d).getD (0,0)
def frozen (k p s d r : ℕ) :=
  (spacing (2^d) ((along (r+stride p s) k).2 - (along r k).2)).log2

variable {k p s d N r : ℕ}

theorem residue_pair (n w e r u : ℕ) (hr : r < 2^w) :
    n % 2^(w+e) = r+2^w*u ↔ n%2^w=r ∧ n/2^w%2^e=u := by
  rw [pow_add,←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_mod n (2^w) (2^e)]
  constructor
  · intro h
    rw [h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hr,zero_add]
    exact ⟨rfl,rfl⟩
  · rintro ⟨a,b⟩
    rw [←a,←b,Nat.mod_add_div]

theorem occupied (hi : k<2*2^p) (pay : d≤2*s+2)
    (hr : r ∈ support k (p+s) d N) :
    route k p s r d = some ((lane k p s d r).1, frozen k p s d r) := by
  obtain ⟨n,_,hit,e⟩ := support_iff.mp hr
  have a : 2^d ∣ ways (r + stride p s * (n / stride p s)) k := by
    rw [←e,stride,Nat.mod_add_div]
    exact hit
  obtain ⟨u,v,h,_⟩ := (route_spec k p s r d _ hi pay).mp a
  rw [lane,h]
  simp only [Option.getD_some,Option.some.injEq,Prod.mk.injEq,true_and]
  unfold route at h
  dsimp only at h
  split at h
  · exact (Prod.mk.inj (Option.some.inj h)).2.symm
  · contradiction

def start (k p s d r : ℕ) := r+stride p s*(lane k p s d r).1

theorem lane_iff (hi : k<2*2^p) (pay : d≤2*s+2)
    (hr : r ∈ support k (p+s) d N) (n : ℕ) :
    view (p+s+frozen k p s d r) (n:D)=view (p+s+frozen k p s d r) (start k p s d r:D)
      ↔ n%2^(p+s)=r ∧ 2^d ∣ ways n k := by
  have h := occupied hi pay hr
  have u := route_bound h
  have a := small hr
  have b : start k p s d r < 2^(p+s+frozen k p s d r) := by
    have t := Nat.mul_le_mul_left (2^(p+s)) u
    rw [Nat.mul_succ] at t
    unfold start stride
    rw [pow_add 2 (p+s)]
    omega
  rw [at_address,map_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt b]
  unfold start stride
  rw [residue_pair _ _ _ _ _ a]
  refine and_congr_right fun e => ?_
  have h' := route_unique _ _ _ _ _ _ _ hi pay h (n / 2^(p+s))
  rw [stride,←e,Nat.mod_add_div,e] at h'
  exact h'.symm

noncomputable def groupOf (k p s d t r : ℕ) :=
  copies (start k p s d r:D) (p+s+t) (p+s+frozen k p s d r)

theorem totals (hi : k<2*2^p) (pay : d≤2*s+2) (N t : ℕ) :
    (support k (p+s+t) d N).card =
    ∑ r ∈ support k (p+s) d N, 2^(t-frozen k p s d r) := by
  have cover : support k (p+s+t) d N =
      (support k (p+s) d N).biUnion (groupOf k p s d t) := by
    ext a
    constructor
    · intro h
      obtain ⟨n,lo,hit,rfl⟩ := support_iff.mp h
      have hr : n%2^(p+s)∈support k (p+s) d N := support_iff.mpr ⟨n,lo,hit,rfl⟩
      exact mem_biUnion.mpr ⟨_,hr,address_of ((lane_iff hi pay hr n).mpr ⟨rfl,hit⟩) _⟩
    · intro h
      obtain ⟨r,hr,m⟩ := mem_biUnion.mp h
      obtain ⟨n,e,a⟩ := continue_at m
      rw [←e]
      exact arbitrarily_late hi (((lane_iff hi pay hr n).mp a).2) _ _
  have low {r a : ℕ} (hr : r ∈ support k (p+s) d N)
      (m : a ∈ groupOf k p s d t r) : a%2^(p+s)=r := by
    obtain ⟨n,e,h⟩ := continue_at m
    rw [←e,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_add_right (p+s) t))]
    exact ((lane_iff hi pay hr n).mp h).1
  have sep : (↑(support k (p+s) d N) : Set ℕ).PairwiseDisjoint (groupOf k p s d t) := by
    intro r hr u hu ne
    exact disjoint_left.mpr fun _ a b => ne ((low hr a).symm.trans (low hu b))
  rw [cover,card_biUnion sep]
  apply sum_congr rfl
  intro r _
  rw [groupOf,number,Nat.add_sub_add_left]

-- A second count groups the occupied endings by waiting time.
def bucket (s : Finset ℕ) (w : ℕ → ℕ) (i : ℕ) :=
  (s.filter (fun r => w r=i)).card

theorem by_wait (s : Finset ℕ) (w : ℕ → ℕ) (t : ℕ) (h : ∀ r ∈ s, w r < 6) :
    ∑ r ∈ s, 2^(t-w r) =
    ∑ i ∈ range 6, bucket s w i * 2^(t-i) := by
  rw [←sum_fiberwise_of_maps_to (g:=w) (t:=range 6) (fun r hr => mem_range.mpr (h r hr))]
  refine sum_congr rfl fun i _ => ?_
  rw [bucket,←Nat.nsmul_eq_mul,←sum_const]
  exact sum_congr rfl fun r hr => by rw [(mem_filter.mp hr).2]

end Window.Drift
