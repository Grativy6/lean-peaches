import Threshold
noncomputable section
namespace Window.Derivative
open scoped Classical
open Window.K Window.Roots Window.Settling Window.Missing Window.Samples Finset

variable {k p s n r b m v d c L : ℕ} {z : D}

theorem same_branch (hi : k<2*2^p) (st : Stable k p s r v) (paid : v≤d)
    (a : n%2^(p+s)=r) (t : m%2^(p+s)=r) :
    ways n k ≡ ways m k [MOD 2^d] ↔ n%2^(p+s+(d-v))=m%2^(p+s+(d-v)) := by
  have f := st.precision hi (n/2^(p+s)) (m/2^(p+s)) (d-v)
  have e1 : r+2^(p+s)*(n/2^(p+s))=n := by rw [←a,Nat.mod_add_div]
  have e2 : r+2^(p+s)*(m/2^(p+s))=m := by rw [←t,Nat.mod_add_div]
  rw [reading,reading,stride,e1,e2,Nat.add_sub_of_le paid] at f
  rw [Window.Address.divide_iff,and_iff_right (a.trans t.symm)]
  exact f

theorem local_length (hi : k<2*2^p) (hk : 0<k) (root : z∈places k)
    (st : Stable k p s (addr (p+s) z) v) (paid : v≤d) :
    radiusBits k d z=p+s+(d-v) := by
  have h := price hi hk root st
  unfold radiusBits
  omega

theorem local_pass (hi : k<2*2^p) (hk : 0<k) (root : z∈places k)
    (st : Stable k p s (addr (p+s) z) v) (paid : v≤d)
    (near : n%2^(p+s)=addr (p+s) z) :
    2^d ∣ ways n k ↔ view (radiusBits k d z) (n:D)=view (radiusBits k d z) z := by
  rw [local_length hi hk root st paid,at_address]
  have ctr : addr (p+s+(d-v)) z∈support k (p+s+(d-v)) d 0 :=
    read_back d 0 (mem_image.mpr ⟨_,root,rfl⟩)
  obtain ⟨x,_,pass,h⟩ := support_iff.mp ctr
  have low : x%2^(p+s)=addr (p+s) z := by
    rw [←Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 (Nat.le_add_right (p+s) (d-v))),
      h,prefix_low _ (Nat.le_add_right _ _)]
  rw [←Nat.modEq_zero_iff_dvd]
  have t := Nat.modEq_zero_iff_dvd.mpr pass
  exact (show ways n k ≡ 0 [MOD 2^d] ↔ ways n k ≡ ways x k [MOD 2^d] from
    ⟨fun e => e.trans t.symm,fun e => e.trans t⟩).trans
    ((same_branch hi st paid near low).trans (by rw [h];rfl))

structure Ready (k p s c : ℕ) : Prop where
  pos : 0<k
  cap : k<2*2^p
  clean : need k (p+s)≤c
  separate : first k≤p+s
  stable : ∀ z∈places k, ∃ v≤c, Stable k p s (addr (p+s) z) v

theorem Ready.wide (ok : Ready k p s c) (paid : c≤d) (root : z∈places k) :
    p+s≤radiusBits k d z := by
  obtain ⟨_,lo,st⟩ := ok.stable _ root
  rw [local_length ok.cap ok.pos root st (lo.trans paid)]
  exact Nat.le_add_right _ _

theorem Ready.passes (ok : Ready k p s c) (paid : c≤d) (root : z∈places k)
    (near : n%2^(p+s)=addr (p+s) z) :
    2^d ∣ ways n k ↔ view (radiusBits k d z) (n:D)=view (radiusBits k d z) z := by
  obtain ⟨_,lo,st⟩ := ok.stable _ root
  exact local_pass ok.cap ok.pos root st (lo.trans paid) near

theorem Ready.cover (ok : Ready k p s c) (paid : c≤d) (L N : ℕ) :
    support k L d N=(places k).biUnion (labels k L d) := by
  ext b
  constructor
  · intro h
    obtain ⟨n,u,a,rfl⟩ := support_iff.mp h
    have x : n%2^(p+s)∈support k (p+s) d N := support_iff.mpr ⟨n,u,a,rfl⟩
    rw [(no_extras ok.pos _ _ N).mpr (ok.clean.trans paid)] at x
    obtain ⟨r,mem,e⟩ := mem_image.mp x
    exact mem_biUnion.mpr ⟨r,mem,address_of ((ok.passes paid mem e.symm).mp a) _⟩
  · intro h
    obtain ⟨r,mem,t⟩ := mem_biUnion.mp h
    obtain ⟨n,e,a⟩ := continue_at t
    have low := (at_address r _ _).mp (coarsen (ok.wide paid mem) a)
    rw [←e]
    exact arbitrarily_late ok.cap ((ok.passes paid mem low).mpr a) _ _

theorem Ready.count (ok : Ready k p s c) (paid : c≤d) (large : p+s≤L) (N : ℕ) :
    (support k L d N).card=∑ z∈places k, 2^(L-radiusBits k d z) := by
  have apart : (↑(places k) : Set D).PairwiseDisjoint (labels k L d) := by
    intro x hx y hy ne
    apply disjoint_left.mpr
    intro a xa ya
    have i := card_image_iff.mp ((distinct_iff k _).mpr ok.separate)
    have low {z : D} (r : z∈places k) (h : a∈labels k L d z) :
        view (p+s) (a:D)=view (p+s) z :=
      coarsen (le_min large (ok.wide paid r)) (membership.mp h).2
    exact ne (i hx hy (congrArg ZMod.val ((low hx xa).symm.trans (low hy ya))))
  rw [ok.cover paid,card_biUnion apart]
  exact sum_congr rfl fun _ _ => number _ _ _

end Window.Derivative
