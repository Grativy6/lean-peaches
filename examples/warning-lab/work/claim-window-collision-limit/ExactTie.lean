import OneNode
namespace Window.FixedPair
open Window.PrimeBand Window.Turn

def Node (a v : ℤ) := a ≡ 15 [ZMOD 17] ∧ v ≡ 2 [ZMOD 17]

variable {n m d : ℕ} {a v z w : ℤ}

theorem one_input : Node (atRow count16 1) (atRow fit16 1) := by
  unfold Node
  decide +kernel

theorem node_iff : Node a v ↔ Fits 17 a v 1 :=
  ⟨fun h => ⟨one_input.1.trans h.1.symm,one_input.2.trans h.2.symm⟩,
    fun h => ⟨h.1.symm.trans one_input.1,h.2.symm.trans one_input.2⟩⟩

theorem node_at (deep : 0<d) (h : Fits (17^d) a v n) (low : n%17=1) :
    Node a v := by
  have step := h.lower (dvd_pow_self 17 deep.ne')
  exact node_iff.mpr ⟨(row_agrees _ (at_one low)).trans step.1,
    (row_agrees _ (at_one low)).trans step.2⟩

theorem first_condition (deep : 0<d) (h : Tied d a v) : Node a v := by
  obtain ⟨x,y,fx,fy,apart⟩ := h
  rcases first_mod_of_same deep (fx.same fy) apart with p|p
  · exact node_at deep fx p.1
  · exact node_at deep fy p.1

theorem offset_six (e : Node a v) : deviation a v ≡ 6 [ZMOD 17] := by
  have c : deviation 15 2 ≡ 6 [ZMOD 17] := by decide +kernel
  exact ((e.2.pow 2).sub (e.1.mul_left _)).trans c

theorem from_offset (eq : v ≡ w [ZMOD (17:ℤ)^d])
    (de : deviation a v ≡ deviation z w [ZMOD (17:ℤ)^d]) :
    a ≡ z [ZMOD (17:ℤ)^d] := by
  have h := (eq.pow 2).sub de
  unfold deviation at h
  rw [sub_sub_cancel,sub_sub_cancel,Int.modEq_iff_dvd,←mul_sub] at h
  rw [Int.modEq_iff_dvd]
  have cancel : Nat.Coprime (17^d) (2^32) :=
    ((by decide : Nat.Coprime 17 2).pow_left d).pow_right 32
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_pow] at h ⊢
  rw [Int.natAbs_mul,Int.natAbs_pow] at h
  exact cancel.dvd_of_dvd_mul_left h

theorem same_node (x : Node a v) (y : Node z w)
    (p : bottom a v ≡ bottom z w [ZMOD ((17^d:ℕ):ℤ)])
    (q : top a v ≡ top z w [ZMOD ((17^d:ℕ):ℤ)]) :
    a ≡ z [ZMOD ((17^d:ℕ):ℤ)] ∧ v ≡ w [ZMOD ((17^d:ℕ):ℤ)] := by
  push_cast at p q ⊢
  obtain ⟨s,t⟩ := local_injective x.2 (offset_six x) y.2 (offset_six y) p q
  exact ⟨from_offset s t,s⟩

theorem zeros {q : ℕ} (dv : q∣shared a v) :
    bottom a v ≡ 0 [ZMOD (q:ℤ)] ∧ top a v ≡ 0 [ZMOD (q:ℤ)] := by
  have l := dvd_trans dv (Nat.gcd_dvd_left _ _)
  have r := dvd_trans dv (Nat.gcd_dvd_right _ _)
  rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd,zero_sub,zero_sub,dvd_neg,dvd_neg,
    Int.natCast_dvd,Int.natCast_dvd]
  exact ⟨l,r⟩

theorem back (deep : 0<d) (node : Node a v) (dv : 17^d∣shared a v) :
    Tied d a v := by
  obtain ⟨x,_,y,_,t⟩ := one_twin deep
  have p : Fits (17^d) (atRow count16 x) (atRow fit16 x) x :=
    ⟨Int.ModEq.refl _,Int.ModEq.refl _⟩
  have q : Fits (17^d) (atRow count16 x) (atRow fit16 x) y := t.2.2.symm
  have distinct : ¬x ≡ y [MOD 17^d] := by
    intro e
    have h : x%17=y%17 := e.of_dvd (dvd_pow_self _ deep.ne')
    have := t.1
    have := t.2.1
    omega
  have l := zeros (obstruction p q distinct)
  have r := zeros dv
  have j := same_node (node_at deep p t.1) node (l.1.trans r.1.symm) (l.2.trans r.2.symm)
  exact ⟨x,y,j,⟨q.1.trans j.1,q.2.trans j.2⟩,distinct⟩

theorem tied_iff (deep : 0<d) :
    Tied d a v ↔ Node a v ∧ 17^d∣shared a v := by
  refine ⟨fun h => ⟨first_condition deep h,?_⟩,fun g => back deep g.1 g.2⟩
  obtain ⟨x,y,g,f,diff⟩ := h
  exact obstruction g f diff

end Window.FixedPair
