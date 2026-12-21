import Agency

/- The exceptional words, including an all-change word, are the
   ones with a nontrivial rotation. Compare them on the rooted
   input before imposing a handoff. -/
namespace Spacing
open Finset RingJob Selection RingDistance Alias Slice
variable {h : ℕ} [NeZero h] {x y : Word h}

theorem width {w : Word h} (t : ¬free w) :
    h.minFac ≤ (sym w).card := by
  have p : (sym w).card ∣ h :=
    Nat.dvd_trans (bounded w) (Nat.gcd_dvd_left _ _)
  exact Nat.minFac_le_of_dvd (at_least_two t) p

theorem gap (p : ¬free x) (q : ¬free y) (ne : x≠y) :
    h.minFac ≤ distance x y :=
  Nat.le_trans (le_min (width p) (width q)) (lower ne)

theorem erased (p : ¬free x) (q : ¬free y) (S : Finset (Fin h))
    (e : ∀ i, i∉S → x i=y i) (bound : S.card<h.minFac) : x=y := by
  have sub : errors x y ⊆ S := by
    intro i m
    exact Classical.byContradiction (fun r => miss.mp m (e i r))
  by_contra ne
  exact (Nat.not_le_of_gt bound) (Nat.le_trans (gap p q ne) (card_le_card sub))

theorem tight (size : 2≤h) (bad : ¬Nat.Prime h) :
    ∃ u v : Word h, u 0=true ∧ v 0=true ∧ ¬free u ∧ ¬free v ∧
      u≠v ∧ distance u v=h.minFac := by
  obtain ⟨d,l,e,s⟩ := (Nat.not_prime_iff_exists_dvd_lt size).mp bad
  let p := h.minFac
  let b := h/p
  have pp : 2≤p := (Nat.minFac_prime (by omega : h≠1)).two_le
  have ph : p<h := Nat.lt_of_le_of_lt (Nat.minFac_le_of_dvd e l) s
  have db : p*b=h := Nat.mul_div_cancel' (Nat.minFac_dvd h)
  have big : 2≤b := by
    by_contra! m
    have z := Nat.mul_le_mul_left p (show b≤1 by omega)
    rw [db,Nat.mul_one] at z
    omega
  let u : Word h := fun _ => true
  let v := RepeatWord.word h b (b-1)
  have m : marked v := RepeatWord.valid db.symm (by omega) (by omega) (by omega)
  have count := RepeatWord.copies db.symm (by omega) (b-1)
  have mult : ¬free v := by
    intro q
    have w : (sym v).card = 1 := (free_iff v).mp q
    change p≤(sym v).card at count
    omega
  have empty : ¬free u := by
    intro r
    obtain ⟨i,y⟩ := (Agency.free_mixed size (show u 0=true from rfl) r).2
    contradiction
  have diff : u ≠ v := by
    intro eq
    obtain ⟨i,z⟩ := m.2
    have g := congrFun eq i
    unfold u at g
    rw [z] at g
    contradiction
  refine ⟨u,v,rfl,m.1,empty,mult,diff,?_⟩
  have err : errors u v=(lit v)ᶜ := by
    ext i
    rw [miss,mem_compl,member]
    exact ne_comm
  have c : (lit v).card=p*(b-1) := RepeatWord.size db.symm (by omega)
  rw [distance,err,card_compl,Fintype.card_fin,c,Nat.mul_sub_left_distrib,Nat.mul_one,db]
  change h-(h-p)=p
  omega

end Spacing
