import FewPerBand
noncomputable section
namespace Window.Prefix
open Window.K Window.Warning Window.Exponents Finset

open Window.Growing
variable {Q L n k f d m b a r t x q p i j u w N z : ℕ}
variable {S : Finset ℕ}
variable {g h c W v j' : ℕ}

theorem too_fast (hk : 2≤k) (den : 0<h) (fast : h<a*k) :
    ¬Speed Q k m r a h := by
  rintro ⟨o,t,c,pt,all⟩
  let g := t*jump k
  let A := floorAt k h c + h*g
  let b := o+t*(k*A)
  have long : jump k ≤ g := Nat.le_mul_of_pos_left _ pt
  have late : A≤b/k := by
    have step := Nat.le_mul_of_pos_left (k*A) pt
    apply (Nat.le_div_iff_mul_le (by omega : 0<k)).mpr
    rw [Nat.mul_comm]; unfold b;omega
  have one : Covered k a h c b := counts_echo (all (k*A)).2
  have two : Covered k a h c (b+k*g) := by
    rw [show b+k*g = o+t*(k*A+k*jump k) by unfold b g; ring]
    exact counts_echo (all _).2
  have bands : h≤(a*k-h)*h := Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt fast)
  exact (spaced hk den fast bands long one two).not_ge late

theorem rate_law (hk : 2≤k) (pm : 0<m) (den : 0<h) :
    Speed Q k m r a h ↔ Reaches Q k m r ∧ a*k≤h :=
  ⟨fun x => ⟨first_label x,le_of_not_gt fun e => too_fast hk den e x⟩,
    fun x => on_path hk pm den x.2 x.1⟩

theorem with_digits (hk : 2≤k) (pm : 0<m) (den : 0<h) (slow : a*k≤h) :
    Speed Q k m r a h ↔ Returns Q k m r :=
  ⟨fun x => later_copy hk pm (first_label x),fun x => on_path hk pm den slow (real_label x)⟩

/-- Every possible label has a regular supply of false leads at the full critical rate.
    In the opposite direction, a single imitation already implies feasibility. -/
theorem critical (hk : 2≤k) (pm : 0<m) :
    Speed Q k m r 1 k ↔ Reaches Q k m r := by
  rw [rate_law hk pm (by omega),one_mul,and_iff_left le_rfl]

theorem read_with_digits (pm : 0<m) :
    (∀ r, Speed Q 16 m r 1 16 → original r) ↔ Forces Q m := by
  constructor
  · intro law x b ok
    exact law _ ((critical (by decide) pm).mpr ⟨x,b,ok,rfl⟩)
  intro law x hx
  obtain ⟨n,b,g,e⟩ := first_label hx
  exact e ▸ law g

theorem sharp107 :
    (∀ r, Speed Q 16 M107 r 1 16 → original r) ↔ 17977≤Q :=
  (read_with_digits (by decide)).trans at_price107

theorem nineteen_with_length :
    Speed 17976 16 M107 r 1 16 ↔ original r ∨ r=gap107 :=
  (with_digits (by decide) (by decide) (by decide) (by decide)).trans (list107 r)

theorem eighteen_with_length :
    Speed 17977 16 M107 r 1 16 ↔ original r :=
  (with_digits (by decide) (by decide) (by decide) (by decide)).trans
    (eighteen (by decide) full107)

theorem one_fifteenth (pos : 0<j)
    (all : ∀ b∈S, j≤b/16-floorAt 16 15 c ∧ b/16-floorAt 16 15 c<2^t*j ∧ Close 16 (b/15-c) b) :
    S.card ≤ t*240 := by
  have h := logarithmic (t:=t) (S:=S) (a:=1) (c:=c)
    (by decide : 2≤16) (by decide : 0<15) (by decide) (D:=15) (by decide) pos
  rw [show cap 16 15 = 240 by decide +kernel] at h
  exact h (by simpa only [Covered,one_mul] using all)

theorem true_count (hk : 2≤k) (pos : 0<j)
    (all : ∀ b∈S, j≤b/k-floorAt k 1 0 ∧ b/k-floorAt k 1 0<2^t*j ∧
      ∃ n, k<n ∧ ways n k=2^b) :
    S.card ≤ t*(k*jump k) := by
  have h := logarithmic (t:=t) (S:=S) (a:=1) (h:=1) (c:=0) (D:=1)
    hk (by decide) (by omega) (by omega) pos
  rw [cap,mul_one] at h
  apply h
  intro b hb
  obtain ⟨lo,hi,n,l,e⟩ := all _ hb
  exact ⟨lo,hi,counts_hit _ _ l e⟩

theorem true_sixteen (pos : 0<j)
    (all : ∀ b∈S, j≤b/16-floorAt 16 1 0 ∧ b/16-floorAt 16 1 0<2^t*j ∧
      ∃ n, 16<n ∧ (∑ v ∈ range 17,n.choose v)=2^b) :
    S.card ≤ t*16 := by
  have u := true_count (S:=S) (t:=t) (by decide : 2≤16) pos
  rw [show 16*jump 16=16 by decide] at u
  apply u
  intro b hb
  obtain ⟨lo,hi,n,l,e⟩ := all _ hb
  exact ⟨lo,hi,n,l,(Window.Center.standard_count n 16).trans e⟩

end Window.Prefix
