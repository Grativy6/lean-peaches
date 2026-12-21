import OddPeriod

/- A repeated ring has a shortest positive shift d. The change at
   the root forces changes at chronological gaps d and 2d. Before
   the latter there are two opposite bits, one of them at gap 1. -/
namespace WindowPeriod
open RingJob Selection Alias OddPeriod Finset
open scoped Fin.NatCast
variable {h k : ℕ} [NeZero h] {x : Word h}

def late (h k : ℕ) := ∀ d, 2≤d → d<h → d∣h → 2*d≤k

theorem multiples (p : Fin h) (m : p∈sym x) (i : ℕ) :
    ((p.val*i : ℕ) : Fin h) ∈ sym x := by
  induction i with
  | zero => simpa using origin x
  | succ i ih =>
    rw [Travel.step]
    have g := diff m (diff (origin x) ih)
    simpa using g

theorem fundamental (b : bad x) :
    ∃ p∈sym x, 2≤p.val ∧ p.val∣h := by
  have ex : (sym x \ {0}).Nonempty := by
    by_contra fail
    apply b.2
    intro s m
    by_contra nz
    exact fail ⟨s,mem_sdiff.mpr ⟨fixes.mpr m,by simpa⟩⟩
  obtain ⟨p,hp,small⟩ := exists_min_image _ Fin.val ex
  obtain ⟨m,g⟩ := mem_sdiff.mp hp
  rw [mem_singleton] at g
  have pos : 0<p.val := Nat.pos_of_ne_zero (fun u => g (Fin.ext u))
  have one := first_shift b.1 m
  refine ⟨p,m,by omega,Nat.dvd_of_mod_eq_zero ?_⟩
  let r := h%p.val
  have l : r<p.val := Nat.mod_lt _ pos
  have u : r<h := by omega
  have z : (r : Fin h) + ((p.val*(h/p.val) : ℕ) : Fin h)=0 := by
    rw [← Nat.cast_add,Nat.mod_add_div,Fin.natCast_self]
  have j := diff (origin x) (multiples p m (h/p.val))
  have a : (r:Fin h)∈sym x := by rw [zero_sub] at j; rwa [eq_neg_of_add_eq_zero_left z]
  rw [Fin.natCast_eq_mk u] at a
  by_contra ne
  have nz : (⟨r,u⟩ : Fin h) ≠ 0 := fun q => ne (congrArg Fin.val q)
  exact Nat.not_le_of_gt l (small _ (mem_sdiff.mpr ⟨a,by simpa⟩))

theorem early_hold (b : marked x) (p : Fin h) (m : p∈sym x) (z : p≠0) :
    ∃ j : Fin h, 0<j.val ∧ j.val<p.val ∧ x j=false := by
  have ex : (univ.filter (fun j => x j=false)).Nonempty := by
    obtain ⟨j,d⟩ := b.2
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,d⟩⟩
  obtain ⟨j,hj,small⟩ := exists_min_image _ Fin.val ex
  have v := (mem_filter.mp hj).2
  refine ⟨j,?_⟩
  have pos : 0<p.val := Nat.pos_of_ne_zero (fun g => z (Fin.ext g))
  have l : 0<j.val := Nat.pos_of_ne_zero (fun u => by
    have c : j=0 := Fin.ext u
    rw [c,b.1] at v
    contradiction)
  refine ⟨l,?_,v⟩
  by_contra! g
  let r : Fin h := ⟨j.val-p.val,by omega⟩
  have e : p+r=j := by
    apply Fin.ext
    rw [Fin.val_add]
    simp only [r,Nat.add_sub_of_le g,Nat.mod_eq_of_lt j.isLt]
  have t : x r=false := (congrFun (fixes.mp m) r).symm.trans (by rw [move,e,v])
  have q := small r (mem_filter.mpr ⟨mem_univ _,t⟩)
  simp only [r] at q
  omega

theorem partner (large : late h k) (fin : k+2≤h) (b : bad x) :
    ∃ s i : Fin h, h-k≤s.val ∧ s.val<i.val ∧ x s=true ∧
      x i ≠ x ⟨h-1,by omega⟩ := by
  obtain ⟨p,m,l,d⟩ := fundamental b
  have step := large p.val l p.isLt d
  have two : 2*p.val<h := by omega
  have pm : p+p∈sym x := by simpa using diff m (diff (origin x) m)
  let s := -(p+p)
  have sm : s∈sym x := by simpa [s] using diff (origin x) pm
  have pv : (p+p).val=2*p.val := by
    rw [Fin.val_add,← two_mul,Nat.mod_eq_of_lt two]
  have nz : p+p≠0 := fun e => by rw [e,Fin.val_zero] at pv;omega
  have sv : s.val=h-2*p.val := by rw [show s= -(p+p) from rfl,Fin.val_neg,ite_eq_right nz,pv]
  have on := Alias.yes b.1 sm
  obtain ⟨j,a,c,t⟩ := early_hold b.1 p m (by intro e;rw [e,Fin.val_zero] at l;omega)
  have r : s.val<(s+j).val := by rw [Fin.val_add,Nat.mod_eq_of_lt (by omega)];omega
  have v : s.val<(s+p).val := by rw [Fin.val_add,Nat.mod_eq_of_lt (by omega)];omega
  cases q : x ⟨h-1,by omega⟩ with
  | true =>
    refine ⟨s,s+j,by omega,r,on,?_⟩
    exact Bool.noConfusion ∘ ((congrFun (fixes.mp sm) j).trans t).symm.trans
  | false =>
    refine ⟨s,s+p,by omega,v,on,?_⟩
    exact Bool.noConfusion ∘ ((congrFun (fixes.mp sm) p).trans (Alias.yes b.1 m)).symm.trans

end WindowPeriod
