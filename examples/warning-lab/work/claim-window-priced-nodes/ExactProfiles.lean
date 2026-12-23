import KeepGoing
noncomputable section
namespace Window.Addresses
open Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {s : Finset ℕ} {i j a n B p q : ℕ} {F : R[X]} {d : ℕ → ℕ}

/-- Read the representative at an absolute output precision. -/
def address (F : R[X]) (s : Finset ℕ) (d : ℕ → ℕ) (i B : ℕ) :=
  walk F s d i (B-(rent s i+d i))

theorem Record.address_ok (h : Record F s d) (hi : i∈s) (low : rent s i+d i≤B) :
    address F s d i B ≡ i [MOD 2^(d i)] ∧ Passes F B (address F s d i B) ∧
      address F s d i B < 2^lengths s B i := by
  have v := h.walk_ok hi (B-(rent s i+d i))
  have e : d i+(B-(rent s i+d i))=B-rent s i := by omega
  dsimp only at v
  rw [e,Nat.add_sub_of_le (show rent s i≤B by omega)] at v
  exact v

theorem Record.within (h : Record F s d) (hi : i∈s) (low : rent s i+d i≤B)
    (start : n≡i [MOD 2^(d i)]) :
    Passes F B n ↔ n≡address F s d i B [MOD 2^lengths s B i] := by
  obtain ⟨e,v,_⟩ := h.address_ok hi low
  have z := h.precision hi start e (lengths s B i)
  rw [lengths,Nat.add_sub_of_le (by omega : rent s i≤B)] at z
  rw [←show (2:R)^B ∣ F.eval (n:R)-F.eval (address F s d i B:R) ↔
    n≡address F s d i B [MOD 2^lengths s B i] from z]
  exact (dvd_sub_left v).symm

def answer (F : R[X]) (s : Finset ℕ) (d : ℕ → ℕ) (B i n : ℕ) :=
  n≡address F s d i B [MOD 2^lengths s B i]

theorem Record.owns (h : Record F s d) (hi : i∈s) (low : rent s i+d i≤B)
    (a : answer F s d B i n) : n≡i [MOD 2^(d i)] :=
  (Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 (by unfold lengths;omega : d i≤lengths s B i)) a).trans
    (h.address_ok hi low).1

theorem Record.only (h : Record F s d) (hi : i∈s) (hj : j∈s)
    (low : rent s i+d i≤B) (next : rent s j+d j≤B)
    (a : answer F s d B i n) (b : answer F s d B j n) : i=j :=
  no_shared hi hj (h.sep i hi) (h.sep j hj) (h.owns hi low a) (h.owns hj next b)

theorem Record.complete (h : Record F s d) (pos : s.Nonempty)
    (low : ∀ i∈s, rent s i+d i≤B) (n : ℕ) :
    Passes F B n ↔ ∃ i∈s, answer F s d B i n := by
  constructor
  · intro read
    obtain ⟨i,hi,p⟩ := variable_cover h.mono h.deg pos h.pay low read
    exact ⟨i,hi,(h.within hi (low i hi) p).mp read⟩
  · rintro ⟨i,hi,p⟩
    exact (h.within hi (low i hi) (h.owns hi (low i hi) p)).mpr p

theorem Record.stable (h : Record F s d) (hi : i∈s) (low : rent s i+d i≤p)
    (le : p≤q) :
    address F s d i p=address F s d i q % 2^lengths s p i := by
  have a := h.address_ok hi low
  have b := h.address_ok hi (low.trans le)
  have c := (h.within hi low b.1).mp (dvd_trans (pow_dvd_pow _ le) b.2.1)
  exact (Nat.mod_eq_of_lt a.2.2).symm.trans (Eq.symm c)

/-- With the high reading in hand we can replace the lifted address by i itself. -/
theorem Record.existing (h : Record F s d) (hi : i∈s) (low : rent s i+d i≤B)
    (pass : Passes F B i) : address F s d i B = i%2^lengths s B i := by
  have same := (h.within hi low (Nat.ModEq.refl _)).mp pass
  exact (Nat.mod_eq_of_lt (h.address_ok hi low).2.2).symm.trans (Eq.symm same)

end Window.Addresses
