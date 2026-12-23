import Packing
noncomputable section
namespace Window.BlockPrice
open Window.FactorGap Window.Beyond Finset Window.K Window.Warning Window.Center

variable {M J A k H U V x y z w i j : ℕ} {s : Finset ℕ}

theorem farther_apart (p : Near M J x) (q : Near M J y)
    (r : Near M J z) (s : Near M J w)
    (xy : x<y) (zw : z<w) (xz : x<z)
    (horizontal : y-x=w-z) (vertical : depthAt M x-depthAt M y=depthAt M z-depthAt M w) :
    displacement M J z w + (y-x) + (depthAt M x-depthAt M y) ≤ displacement M J x y := by
  have t := balance p q xy
  have u := balance r s zw
  rw [←horizontal,←vertical] at u
  have gap := Nat.mul_le_mul_left (y-x) (down p r xz)
  have step := Nat.mul_le_mul_right (depthAt M x-depthAt M y) (by omega : y+1≤w)
  rw [Nat.mul_succ] at gap
  rw [Nat.succ_mul] at step
  omega

theorem coarser (p : Near M J x) (q : Near M J y)
    (r : Near M J z) (s : Near M J w)
    (xy : x<y) (zw : z<w) (xz : x<z)
    (h : y-x=U) (g : w-z=U)
    (v : depthAt M x-depthAt M y=V) (t : depthAt M z-depthAt M w=V) :
    displacement M J z w/V < displacement M J x y/V := by
  have full := farther_apart p q r s xy zw xz (h.trans g.symm) (v.trans t.symm)
  have pos : 0<V := by have := down p q xy;omega
  have small := Nat.div_le_div_right (c:=V)
    (by omega : displacement M J z w+V ≤ displacement M J x y)
  rw [Nat.add_div_right _ pos] at small
  exact small

theorem steppers {f : ℕ → ℕ} (ok : ∀ x∈s, Near M J x ∧ Near M J (f x) ∧ x<f x ∧
    f x-x=U ∧ depthAt M x-depthAt M (f x)=V) :
    s.card≤2*J/V+1 := by
  have lt (x) (hx : x∈s) (z) (hz : z∈s) (le : x<z) :
      displacement M J z (f z)/V < displacement M J x (f x)/V := by
    obtain ⟨p,q,xy,h,v⟩ := ok x hx
    obtain ⟨r,w,zw,g,t⟩ := ok z hz
    exact coarser p q r w xy zw le h g v t
  apply decode_bound (f:=fun x => displacement M J x (f x)/V)
  · intro x hx
    obtain ⟨p,q,_⟩ := ok _ hx
    exact Nat.div_le_div_right (move_cost p q).le
  intro x hx z hz eq
  exact le_antisymm (le_of_not_gt (fun l => (lt z hz x hx l).ne eq))
    (le_of_not_gt (fun l => (lt x hx z hz l).ne eq.symm))

open scoped Classical

theorem crowded (scale : M≤(A*k)*(A*k)) (good : ∀ x∈s,k/128<x ∧ Near M J x)
    (big : fall A<2^i) :
    (s.filter (nextTo s A)).card ≤ move A*(fall A+i*(2*J)) := by
  let r := s.filter (nextTo s A)
  have pairs (x : ℕ) : ∃ y, x∈r → y∈s ∧ x<y ∧ y-x≤move A := by
    by_cases inR : x∈r
    · obtain ⟨y,spec⟩ := (mem_filter.mp inR).2
      exact ⟨y,fun _ => spec⟩
    exact ⟨0,fun h => (inR h).elim⟩
  choose f next using pairs
  let dx x := f x-x
  let dy x := depthAt M x-depthAt M (f x)
  have xspan : Set.MapsTo dx ↑r ↑(Icc 1 (move A)) := by
    intro x hx
    obtain ⟨_,le,v⟩ := next x hx
    exact mem_Icc.mpr ⟨by unfold dx; omega,v⟩
  have yspan (x) (hx : x∈r) : dy x∈Icc 1 (fall A) := by
    obtain ⟨hi,lt,near⟩ := next x hx
    obtain ⟨l,p⟩ := good x (mem_filter.mp hx).1
    have q := (good _ hi).2
    exact mem_Icc.mpr ⟨by unfold dy;have := down p q lt;omega,
      small_fall scale l p q lt near⟩
  have one (u : ℕ) : (r.filter fun x => dx x=u).card≤fall A+i*(2*J) := by
    have ok : Set.MapsTo dy ↑(r.filter fun x => dx x=u) ↑(Icc 1 (fall A)) :=
      fun x hx => yspan x (mem_filter.mp hx).1
    rw [card_eq_sum_card_fiberwise ok]
    apply le_trans _ (Nat.add_le_add_left (harmonic big (2*J)) _)
    calc
      _ ≤ ∑ v∈Icc 1 (fall A),(2*J/v+1) := by
        apply sum_le_sum
        intro v _
        apply steppers (f:=f) (U:=u)
        intro x hx
        obtain ⟨m,b⟩ := mem_filter.mp hx
        obtain ⟨q,c⟩ := mem_filter.mp m
        obtain ⟨nextMem,le,_⟩ := next _ q
        exact ⟨(good _ (mem_filter.mp q).1).2,(good _ nextMem).2,le,c,b⟩
      _ = _ := by rw [sum_add_distrib,add_comm];simp
  rw [card_eq_sum_card_fiberwise xspan]
  exact (sum_le_sum (fun u _ => one u)).trans_eq (by simp)

end Window.BlockPrice
