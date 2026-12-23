import Spacing
noncomputable section
namespace Window.Prefix
open Window.K Window.Warning Window.Exponents Finset

open Window.Growing
variable {Q L n k f d m b a r t x q p i j u w N z : ℕ}
variable {S : Finset ℕ}
variable {g h c W v j' D : ℕ}

def cap (k D : ℕ) := k*jump k*D

def bandID (k h c D J b : ℕ) := (b%(k*jump k),D*(b/k-floorAt k h c)/J)

theorem bucket (hk : 2≤k) (den : 0<h) (fast : h<a*k)
    (bands : h≤(a*k-h)*D) (pos : 0<j)
    (low : j≤b/k-floorAt k h c) (lt : b<v) (same : bandID k h c D j b=bandID k h c D j v)
    (one : Covered k a h c b) (two : Covered k a h c v) : False := by
  have e := Prod.mk.inj same
  have span := track hk den fast bands lt e.1 one two
  have ineq := Nat.div_mul_le_self (D*(b/k-floorAt k h c)) j
  have hi : D*(v/k-floorAt k h c)/j < D*(b/k-floorAt k h c)/j+1 := by rw [e.2];omega
  rw [Nat.div_lt_iff_lt_mul pos, Nat.add_mul,one_mul] at hi
  have le : b/k≤v/k := Nat.div_le_div_right lt.le
  rw [show v/k-b/k=(v/k-floorAt k h c)-(b/k-floorAt k h c) by omega, Nat.mul_sub] at span
  omega

theorem few (hk : 2≤k) (den : 0<h) (fast : h<a*k)
    (bands : h≤(a*k-h)*D) (pos : 0<j)
    (all : ∀ b∈S, j≤b/k-floorAt k h c ∧ b/k-floorAt k h c<2*j ∧ Covered k a h c b) :
    S.card ≤ cap k D := by
  let target := range (k*jump k) ×ˢ Ico D (2*D)
  have size : target.card=cap k D := by
    unfold target
    rw [card_product,card_range,Nat.card_Ico,cap,
      show 2*D-D=D by omega]
  rw [←size]
  apply card_le_card_of_injOn (bandID k h c D j)
  · intro b hb
    obtain ⟨lo,hi,_⟩ := all b hb
    apply mem_product.mpr
    refine ⟨mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos (by omega) (jump_pos k))),mem_Ico.mpr ⟨?_,?_⟩⟩
    · exact (Nat.le_div_iff_mul_le pos).mpr (Nat.mul_le_mul_left _ lo)
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    have posD : 0<D := Nat.pos_of_ne_zero fun e => by rw [e,mul_zero] at bands;omega
    have lt := Nat.mul_lt_mul_of_pos_left hi posD
    nlinarith only [lt]
  intro b hb v hv eq
  obtain ⟨l,_,u⟩ := all b hb
  obtain ⟨r,_,w⟩ := all v hv
  rcases lt_trichotomy b v with lt|e|gt
  · exact (bucket hk den fast bands pos l lt eq u w).elim
  · exact e
  exact (bucket hk den fast bands pos r gt eq.symm w u).elim

theorem logarithmic (hk : 2≤k) (den : 0<h) (fast : h<a*k)
    (bands : h≤(a*k-h)*D) (pos : 0<j)
    (all : ∀ b∈S, j≤b/k-floorAt k h c ∧ b/k-floorAt k h c<2^t*j ∧ Covered k a h c b) :
    S.card ≤ t*cap k D := by
  induction t generalizing S with
  | zero =>
    have none : S=∅ := eq_empty_iff_forall_notMem.mpr fun b hb => by
      obtain ⟨lo,hi,_⟩ := all b hb
      rw [pow_zero,one_mul] at hi;omega
    rw [none,card_empty,zero_mul]
  | succ t ih =>
    let P := fun b : ℕ => b/k-floorAt k h c<2^t*j
    have s := ih (S:=S.filter P) fun b hb => by
      obtain ⟨inS,small⟩ := mem_filter.mp hb
      exact ⟨(all b inS).1,small,(all b inS).2.2⟩
    have gt : j≤2^t*j := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    have upper : (S.filter (fun b => ¬P b)).card≤cap k D := by
      apply few hk den fast bands (pos.trans_le gt)
      intro b hb
      obtain ⟨inS,high⟩ := mem_filter.mp hb
      obtain ⟨_,lt,good⟩ := all b inS
      rw [pow_succ',Nat.mul_assoc] at lt
      exact ⟨le_of_not_gt high,lt,good⟩
    rw [←card_filter_add_card_filter_not (s:=S) P,Nat.succ_mul]
    exact Nat.add_le_add s upper

end Window.Prefix
