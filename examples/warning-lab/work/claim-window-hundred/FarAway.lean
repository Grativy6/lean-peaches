import SixQuestions
noncomputable section
namespace Window.Hundred
open Window.K Window.Warning Window.Exponents Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}


/-- A false lead can pass every allowed prime test above any two cutoffs. -/
def far (m L b : ℕ) := L<b ∧ ∃ n>L, FalseLead m b n

theorem admits {L : ℕ} (h : far m L b) : Observed 16 m b := by
  obtain ⟨_,n,_,_,_,_,ok⟩ := h
  exact ⟨n,ok⟩

theorem transport (good : Tight m) (big : 32<m) (L : ℕ) (S : Finset ℕ)
    (pos : 0<r) (val : r∈tags) :
    ∃ b, far m L b ∧ b%m=r ∧ ∀ d∈S, d∣b ↔ d∣r := by
  let p := ∏ d ∈ S.erase 0, d
  let step := m*p*(L+1)
  have hp : 0<p := prod_pos fun d h => Nat.pos_of_ne_zero (mem_erase.mp h).1
  have lt : L<step := Nat.lt_of_lt_of_le (Nat.lt_succ_self L)
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) hp))
  have dv : m∣step := dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have rem : (r+step)%m=r := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd dv, add_zero, Nat.mod_mod, (tiny_labels big val).2]
  have ok := (late_screen (b:=r+step) good big).mpr (by rw [rem]; exact in_tags.mp val)
  refine ⟨r+step,⟨by omega,ok L⟩,rem,?_⟩
  intro d hd
  by_cases z : d=0
  · subst d; simp only [zero_dvd_iff];omega
  have dp : d∣p := dvd_prod_of_mem id (mem_erase.mpr ⟨z,hd⟩)
  exact Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dp m) _)

def farFixed (m L : ℕ) (S : Finset ℕ) :=
  ∀ ⦃x y⦄, far m L x → far m L y → (∀ d∈S, d∣x ↔ d∣y) → x%m=y%m

theorem still_eleven (good : Tight m) (big : 32<m) {L : ℕ} {S : Finset ℕ}
    (ok : farFixed m L S) : eleven⊆S := by
  intro d hd
  obtain ⟨p,_,j,_,hp,eq,u,v,ne⟩ := neighbours _ hd
  subst d
  obtain ⟨x,fx,ex,ax⟩ := transport good big L S (pow_pos hp.pos _) u
  obtain ⟨y,fy,ey,ay⟩ := transport good big L S (pow_pos hp.pos _) v
  by_contra miss
  apply ne
  refine ex.symm.trans ((ok fx fy ?_).trans ey)
  intro e h
  exact (ax _ h).trans ((only_test hp (fun w => miss (w ▸ h))).trans (ay _ h).symm)

def farQuiz (m L : ℕ) (T : Quiz) := ∀ ⦃b⦄, far m L b → answer b T = b%m

theorem same_route (good : Tight m) (big : 32<m) {L : ℕ} {T : Quiz}
    (ok : farQuiz m L T) (pos : 0<r) (val : r∈tags) : answer r T=r := by
  obtain ⟨x,fx,ex,ax⟩ := transport good big L (seen r T) pos val
  exact (same_path T (fun d h => (ax d h).symm)).trans ((ok fx).trans ex)

theorem still_six (good : Tight m) (big : 32<m) {L : ℕ} {T : Quiz}
    (ok : farQuiz m L T) : firstSix ⊆ seen 1 T := by
  intro p hp
  obtain ⟨prime,val⟩ :=
    (show ∀ p∈firstSix, Nat.Prime p ∧ p∈tags by decide +kernel) p hp
  by_contra miss
  have same : answer 1 T=answer p T := by
    apply same_path
    intro d hd
    rw [Nat.dvd_prime prime,Nat.dvd_one]
    exact (or_iff_left (fun (e : d=p) => miss (e ▸ hd))).symm
  rw [same_route good big ok (by decide : 0<1) (by decide),
    same_route good big ok prime.pos val] at same
  exact prime.ne_one same.symm

theorem prices_at_infinity (L : ℕ) :
    IsLeast {z | ∃ S, farFixed ceiling L S ∧ S.card=z} 11 ∧
    IsLeast {z | ∃ T, farQuiz ceiling L T ∧ depth T=z} 6 := by
  have big : 32<ceiling := by decide
  have fx : farFixed ceiling L eleven :=
    fun _ _ x y => enough_fixed proved prices.2.2 (admits x) (admits y)
  have ad : farQuiz ceiling L six := fun _ h => adaptive proved prices.2.2 (admits h)
  refine ⟨⟨⟨eleven,fx,prices.1⟩,?_⟩,⟨⟨six,ad,table.1⟩,?_⟩⟩
  · rintro z ⟨S,ok,rfl⟩
    rw [←prices.1]
    exact card_le_card (still_eleven proved big ok)
  rintro z ⟨T,ok,rfl⟩
  rw [show 6=firstSix.card by decide +kernel]
  exact (card_le_card (still_six proved big ok)).trans (path_bound T)

end Window.Hundred
