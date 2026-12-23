import Cells

noncomputable section
namespace Window.Roots
open Window.Settling Window.Slots Window.K Window.Rung Window.Warning Window.Census
open Window.Cover (End First Slice atlas first_unique)
open Finset Polynomial

theorem owns_label {k b : ℕ} {s : Seed} {z : D} (hk : 0<k) (good : Live k s)
    (le : s.v ≤ b) (mark : Cell k s z) (root : z∈places k) :
    view (label k b 0 s).1 z = view (label k b 0 s).1 ((label k b 0 s).2 : D) := by
  have lo : k.log2+s.a ≤ (label k b 0 s).1 := Nat.le_add_right _ _
  obtain ⟨n,same,dv⟩ := row_view root b (label k b 0 s).1
  have fit := cell_word mark lo same
  have eq := (label_iff hk good le (dvd_zero _)).mpr
    ⟨fit,(Nat.modEq_zero_iff_dvd.mpr dv).symm⟩
  rw [←same,map_natCast,map_natCast,ZMod.natCast_eq_natCast_iff]
  exact Eq.trans eq (Nat.mod_eq_of_lt (short good)).symm

theorem shared {k b : ℕ} {a : End} (h : First (Slice k b 0) a)
    {z : D} (atZ : view a.1 z = view a.1 (a.2:D))
    {d : ℕ} (le : a.1≤d) : Window.Cover.Fits a (view d z).val := by
  have u := (coarsen le (show view d ((view d z).val:D) = view d z by
    rw [map_natCast,ZMod.natCast_zmod_val])).trans atZ
  rw [map_natCast,map_natCast,ZMod.natCast_eq_natCast_iff] at u
  exact Eq.trans u (Nat.mod_eq_of_lt h.1)

theorem all_used {k B c : ℕ} (hk : 0<k) (ok : forest k B 0=some c) :
    (seeds k B).length ≤ (places k).card := by
  classical
  let b := B+1
  have lt : B<b := Nat.lt_succ_self _
  have choose (a : End) : ∃ z : D, a∈atlas k b 0 →
      z∈places k ∧ view a.1 z = view a.1 (a.2:D) := by
    by_cases e : a∈atlas k b 0
    · have h := e
      rw [←agrees hk ok lt (dvd_zero _),List.mem_toFinset,marks,List.mem_map] at h
      obtain ⟨s,mem,rfl⟩ := h
      obtain ⟨valid,v⟩ := (complete hk ok).1 _ mem
      obtain ⟨z,root,eq⟩ := branch_root hk valid
      have r := (places_iff k z).mpr root
      exact ⟨z,fun _ => ⟨r,owns_label hk valid (v.trans lt.le) eq r⟩⟩
    · exact ⟨0,fun u => (e u).elim⟩
  choose point spec using choose
  rw [←number hk ok lt (dvd_zero _)]
  apply card_le_card_of_injOn point (fun a mem => (spec _ mem).1)
  intro a ha w hw e
  have f := (Window.Cover.mem_book.mp ha).2
  have g := (Window.Cover.mem_book.mp hw).2
  have l := (spec _ ha).2
  rw [e] at l
  exact first_unique f g (shared f l (le_max_left a.1 w.1))
    (shared g (spec _ hw).2 (le_max_right a.1 w.1))

theorem exact_count {k B c : ℕ} (hk : 0<k) (ok : forest k B 0=some c) :
    (seeds k B).length = (places k).card :=
  Nat.le_antisymm (all_used hk ok) (root_bound hk ok)

theorem common_count {k B H c d : ℕ} (hk : 0<k)
    (h : forest k B 0=some c) (t : forest k H 0=some d) :
    (seeds k B).length = (seeds k H).length :=
  (exact_count hk h).trans (exact_count hk t).symm

theorem forest_pattern {k B c : ℕ} (hk : 0<k) (ok : forest k B 0=some c) :
    Pattern k (seeds k B).length := by
  rw [exact_count hk ok]
  exact pattern hk (zero_simple hk ok)

theorem certified_tail {k B c : ℕ} (hk : 16≤k) (ok : forest k B 0=some c)
    (s : Finset ℕ) (hits : ∀ n∈s, budget k≤n.log2 ∧ Extra n k) :
    s.card ≤ (seeds k B).length := by
  rw [exact_count (by omega : 0<k) ok]
  exact tail_injects hk s hits

end Window.Roots
