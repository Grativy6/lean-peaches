import Calendar

/- For the late recording, a smaller transfer made before gap c
   works if there are b additional changes between c and k.
   Each full block of a repeated input supplies another change. -/
namespace MiddleDates
open GapWord Actual WindowPeriod Finset Alias SwapBits
open scoped Fin.NatCast
variable {n k c b d : ℕ} {p : Word} {e : Bool}

def inside (n k c : ℕ) (p : Word) := (p.drop (n-k)).take (k-c)

theorem size (t : p.length=n) (l : k≤n) (v : c≤k) :
    (inside n k c p).length=k-c := by
  simp only [inside,List.length_take,List.length_drop,t]
  omega

theorem at_date (l : k≤n) {j : ℕ} (a : c<j) (u : j≤k)
    (y : wrap n e p ⟨n+2-j,by omega⟩=true) :
    bit (inside n k c p) (k-j)=true := by
  have g : 2≤(⟨n+2-j,by omega⟩ : Fin (n+2)).val := by simp only;omega
  rw [value e p g] at y
  simp only [bit,inside,List.getElem?_take,List.getElem?_drop]
  rw [ite_eq_left (by omega : k-j<k-c),show n-k+(k-j)=n+2-j-2 by omega]
  exact y

theorem chron (d : Fin (n+2)) (m : d∈sym (wrap n e p))
    (i : ℕ) (t : d.val*i<n+2) (pos : 0<d.val*i) :
    wrap n e p ⟨n+2-d.val*i,by omega⟩=true := by
  have z := multiples d m i
  have h : -((d.val*i : ℕ) : Fin (n+2))∈sym (wrap n e p) := by
    simpa using diff (origin (wrap n e p)) z
  have eq : -((d.val*i : ℕ) : Fin (n+2))=⟨n+2-d.val*i,by omega⟩ := by
    rw [Fin.natCast_eq_mk t]
    apply Fin.ext
    rw [Fin.val_neg,ite_eq_right (by intro e;have t0 := congrArg Fin.val e; exact pos.ne' t0)]
  rw [eq] at h
  have s := congrFun (fixes.mp h) 0
  simpa [RingJob.move,wrap,start] using s

theorem enough (len : p.length=n) (l : k≤n) (v : c≤k)
    (period : Fin (n+2)) (m : period∈sym (wrap n e p)) (a : 0<period.val)
    (w : c+b*period.val≤k) : b≤changes (inside n k c p) := by
  let d := period.val
  let j := fun i : Fin b => d*(c/d+1+i.val)
  have rangeOf (i : Fin b) : c<j i ∧ j i≤k := by
    have low := Nat.mod_lt c a
    have eq := Nat.mod_add_div c d
    have h := Nat.mul_le_mul_left d i.isLt
    change c+b*d ≤ k at w
    rw [Nat.mul_comm b d] at w
    rw [Nat.mul_succ] at h
    change c%d<d at low
    unfold j
    rw [Nat.mul_add,Nat.mul_succ]
    omega
  let y := inside n k c p
  have sy : y.length=k-c := size len l v
  let idx : Fin b → Fin y.length :=
    fun i => ⟨k-j i,by have := rangeOf i; omega⟩
  have g : univ.image idx ⊆ Slice.lit y.get := by
    apply image_subset_iff.mpr
    intro i _
    apply Slice.member.mpr
    obtain ⟨r,s⟩ := rangeOf i
    have h := chron period m (c/d+1+i.val)
      (by change j i<n+2;omega) (by change 0<j i;omega)
    have t := at_date l r s h
    rw [get (by change k-j i<y.length;omega)] at t
    exact t
  have inj : Function.Injective idx := by
    intro i u z
    have eq : k-j i=k-j u := congrArg Fin.val z
    have l₁ := rangeOf i
    have l₂ := rangeOf u
    have j0 : j i=j u := by omega
    have e := Nat.eq_of_mul_eq_mul_left a j0
    exact Fin.ext (Nat.add_left_cancel e)
  have z := card_le_card g
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at z
  have eq := Actual.count y.get
  rw [List.ofFn_get] at eq
  rw [show inside n k c p=y from rfl,eq]
  exact z

end MiddleDates
