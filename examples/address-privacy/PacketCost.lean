import Packet

/- The minimum packet alphabet. Three different clock pairs can
   share one pair of physical addresses on a single positive join.
   With two positive joins for one label a full rectangle exists. -/
namespace PacketCost
open Blocks ClockPair Packet
variable {k n m : Nat}

theorem extend {B : Layout k n} {s : Nat → Nat → Fin m}
    (q : separates B s) {p} (le : m ≤ p) : possible B p := by
  refine ⟨fun r f => ⟨(s r f).val,Nat.lt_of_lt_of_le (s r f).isLt le⟩,?_⟩
  intro a r f i j x y u v e
  exact q a r f i j x y u v (Fin.ext (congrArg (@Fin.val p) e))

theorem collision {B : Layout k n} {s : Nat → Nat → Fin m}
    (q : separates B s) {a r f i j} (p : legal n r f) (h : legal n i j)
    (x : B.site r a=B.site i a) (y : B.site f a=B.site j a)
    (ne : ¬(r=i ∧ f=j)) : (s r f).val ≠ (s i j).val :=
  fun e => ne (q a r f i j p h x y (Fin.ext e))

theorem two {B : Layout k n} (p : possible B m) (l : 0<n) : 2≤m := by
  obtain ⟨s,q⟩ := p
  have a : legal n 0 0 := by unfold legal;omega
  have b : legal n 1 1 := by unfold legal;omega
  have e := B.contact 0 l
  have ne := collision q a b e.symm e.symm (by omega)
  have := (s 0 0).isLt
  have := (s 1 1).isLt
  omega

theorem triangle {B : Layout k n} (p : possible B m) (l : 2≤n) : 3≤m := by
  obtain ⟨s,q⟩ := p
  have a : legal n 1 1 := by unfold legal;omega
  have b : legal n 2 1 := by unfold legal;omega
  have c : legal n 2 2 := by unfold legal;omega
  have e := B.contact 1 l
  have h := collision q a b e.symm rfl (by omega)
  have j := collision q a c e.symm e.symm (by omega)
  have z := collision q b c rfl e.symm (by omega)
  have := (s 1 1).isLt
  have := (s 2 1).isLt
  have := (s 2 2).isLt
  omega

theorem rectangle {B : Layout k n} (p : possible B m) (again : repeated B) :
    4≤m := by
  obtain ⟨s,q⟩ := p
  obtain ⟨i,j,l,u,v,w⟩ := again
  have a : legal n j i := by unfold legal;omega
  have b : legal n (j+1) i := by unfold legal;omega
  have c : legal n j (i+1) := by unfold legal;omega
  have d : legal n (j+1) (i+1) := by unfold legal;omega
  have x := (B.contact i (by omega)).symm
  rw [w] at x
  have y := (B.contact j v).symm
  have ab := collision q a b y rfl (by omega)
  have ac := collision q a c rfl x (by omega)
  have ad := collision q a d y x (by omega)
  have bc := collision q b c y.symm x (by omega)
  have bd := collision q b d rfl x (by omega)
  have cd := collision q c d y rfl (by omega)
  have := (s j i).isLt
  have := (s (j+1) i).isLt
  have := (s j (i+1)).isLt
  have := (s (j+1) (i+1)).isLt
  omega

theorem exact_price (hk : 2≤k) (B : Layout k n) (l : 2≤n) (m : Nat) :
    possible B m ↔ 3≤m ∧ (repeated B → 4≤m) := by
  constructor
  · intro p
    exact ⟨triangle p l,rectangle p⟩
  rintro ⟨g,h⟩
  by_cases e : repeated B
  · exact extend (two_bits hk B) (h e)
  exact extend (triple hk B e) g

theorem small (B : Layout k 1) (m : Nat) :
    possible B m ↔ 2≤m := by
  refine ⟨fun p => two p (by decide),fun h => extend (s:=fun r _ => Tick.parity r) ?_ h⟩
  intro a r f i j p q _ _ e
  have v := congrArg Fin.val e
  simp only [Tick.parity] at v
  unfold legal at *
  omega

end PacketCost
