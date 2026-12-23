import IntegerModels
noncomputable section
namespace Window.Addresses
open Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {s : Finset ℕ} {k a w i j n b p : ℕ} {t : ℕ → ℕ}

def request (s : Finset ℕ) (w i : ℕ) := rent s i+radius s i-w

theorem Meter.normal (H : Meter k a w s) : Record (reports k) s (radius s) := by
  simpa [shiftedCount] using H.valid (y:=0) (dvd_zero _)

theorem Meter.exact (H : Meter k a w s) (hi : i∈s) :
    request s w i+w = rent s i+radius s i :=
  Nat.sub_add_cancel (H.normal.floor (scaled_all k H.factorial) hi)

theorem Meter.full_cell (H : Meter k a w s) (hi : i∈s)
    (hx : n≡i [MOD 2^radius s i]) : 2^request s w i∣ways n k := by
  apply ((genuine k).level H.factorial n _).mp
  rw [H.exact hi]
  have v := (H.normal.precision hi hx (Nat.ModEq.refl _) (radius s i)).mpr hx
  simpa [Passes] using dvd_add v (H.normal.pay i hi)

theorem moved_exact (hx : n≡i [MOD 2^radius s i]) (b c : ℕ) :
    (2:R)^c∣(withoutNode s i).eval (n:R)*2^b ↔ c≤rent s i+b := by
  obtain ⟨z,odd,E⟩ := (inside le_rfl hx).unit
  have e : (withoutNode s i).eval (n:R)=differences s i*z := by
    simpa only [withoutNode,differences,distProd,eval_prod,eval_sub,eval_X,eval_C] using E
  rw [e,mul_right_comm,odd.cancel]
  exact ((rent_exact s i).mul (show Exact ((2:R)^b) b from
    ⟨dvd_refl _,dvd_refl _⟩)).iff_dvd _

theorem movement (H : Meter k a w s) (hi : i∈s) (rad : radius s i=b+1)
    (enough : w≤rent s i+b) (cover : ∀ j∈s, j≤2^p) (fund : b+1≤p)
    (x : ℕ) (hx : x≡i [MOD 2^radius s i]) (c : ℕ) :
    2^c∣change s i (2^p) b w x ↔ w+c≤rent s i+b := by
  have m : x+2^p≡i [MOD 2^radius s i] := by
    have e : x≡x+2^p [MOD 2^p] := (first_new x p).1
    exact (e.symm.of_dvd (Nat.pow_dvd_pow _ (by omega))).trans hx
  rw [change_pass H.product hi cover rad.le enough,mul_comm ((2:R)^b)]
  exact moved_exact m _ _

theorem other_node (H : Meter k a w s) (hi : i∈s) (hj : j∈s) (ne : j≠i)
    (rad : radius s i=b+1) (enough : w≤rent s i+b) (cover : ∀ j∈s, j≤2^p)
    (pay : w+t j≤p) : 2^(t j)∣change s i (2^p) b w j := by
  rw [change_pass H.product hi cover rad.le enough]
  apply dvd_mul_of_dvd_right
  rw [withoutNode,eval_prod]
  apply dvd_trans _ (Finset.dvd_prod_of_mem
      (fun u : ℕ => (X-C (u:R) : R[X]).eval ((j+2^p:ℕ):R)) (mem_erase.mpr ⟨ne,hj⟩))
  rw [eval_sub,eval_X,eval_C,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,add_sub_cancel_left]
  exact pow_dvd_pow _ pay

end Window.Addresses
