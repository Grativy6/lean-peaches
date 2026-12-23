import FriendlyCounter
noncomputable section
namespace Window.Addresses
open Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {s : Finset ℕ} {k a w i j b p B : ℕ} {t : ℕ → ℕ}

def Agrees (k : ℕ) (s : Finset ℕ) (t f : ℕ → ℕ) :=
  ∀ i∈s, f i≡ways i k [MOD 2^(t i)]

def Supported (k : ℕ) (s : Finset ℕ) (t : ℕ → ℕ) (B : ℕ) :=
  ∀ (P : R[X]) (f : ℕ → ℕ), Model k P f → Agrees k s t f →
    ∀ i∈s, ∃ n : ℕ, n≡i [MOD 2^radius s i] ∧ 2^B∣f n

theorem lift_change (H : Meter k a w s) (hi : i∈s) (miss : t i<request s w i) :
    ∃ (P : R[X]) (f : ℕ → ℕ), Model k P f ∧ Agrees k s t f ∧
      ∀ n : ℕ, n≡i [MOD 2^radius s i] → ¬2^request s w i∣f n := by
  have cost := H.exact hi
  have pos : 0<radius s i := by
    by_contra! low
    have e : s.erase i=∅ := by
      by_contra ne
      obtain ⟨j,hj⟩ := ne_empty_iff_nonempty.mp ne
      have := reach (le_refl (radius s i)) hj
      omega
    rw [rent,e,sum_empty] at cost
    omega
  obtain ⟨b,rad⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have enough : w≤rent s i+b := by omega
  let p := s.sup (fun j => j+w+t j) + radius s i
  have bound (j) (hj : j∈s) : j+w+t j≤p :=
    (le_sup (f:=fun j => j+w+t j) hj).trans (Nat.le_add_right _ _)
  have cover (j) (hj : j∈s) : j≤2^p :=
    le_trans (by have := bound j hj;omega : j≤p) Nat.lt_two_pow_self.le
  have l : b+1≤p := by unfold p;omega
  obtain ⟨u,_,form⟩ := depth_form H.factorial
  refine ⟨_,_,altered_ok H.product hi cover rad.le enough H.size form,?_,?_⟩
  · intro j hj
    have h : 2^(t j)∣change s i (2^p) b w j := by
      by_cases eq : j=i
      · subst j
        apply (movement H hi rad enough cover l i (Nat.ModEq.refl _) _).mpr
        omega
      exact other_node (t:=t) H hi hj eq rad enough cover (by have := bound j hj;omega)
    unfold addCount
    exact (Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr h)).trans (by rw [add_zero])
  · intro n hn
    have low := H.full_cell hi hn
    unfold addCount
    rw [Nat.dvd_add_right low, movement H hi rad enough cover l n hn]
    omega

theorem counts_price (H : Meter k a w s) (late : stopAt s w≤B) :
    Supported k s t B ↔ ∀ i∈s, request s w i≤t i := by
  constructor
  · intro promise i hi
    by_contra! miss
    obtain ⟨P,f,model,agree,no⟩ := lift_change H hi miss
    obtain ⟨n,hn,good⟩ := promise P f model agree i hi
    exact no n hn (dvd_trans (Nat.pow_dvd_pow _ ((Nat.sub_le_sub_right (to_top hi) w).trans late)) good)
  · intro ok P f hyp agree i hi
    have fund : Funded P s (radius s) := by
      intro j hj
      have m := (agree j hj).of_dvd (Nat.pow_dvd_pow _ (ok j hj))
      have z := Nat.modEq_zero_iff_dvd.mp (m.trans (Nat.modEq_zero_iff_dvd.mpr (H.tests j hj)))
      rw [←H.exact hj]
      exact (hyp.level H.factorial _ _).mpr z
    have recd : Record P s (radius s) :=
      ⟨hyp.mono,hyp.deg.trans H.size.symm,fund,fun _ _ => le_rfl⟩
    have size : rent s i+radius s i≤B+w := by
      unfold stopAt at late;have := to_top hi;omega
    obtain ⟨here,test,_⟩ := recd.address_ok hi size
    exact ⟨_,here,(hyp.level H.factorial _ _).mp test⟩

end Window.Addresses
