import Decision
import Atlas

noncomputable section
namespace Window.Roots
open Window.Settling Window.Slots Window.K Window.Rung Window.Block
open Finset Polynomial

def Cell (k : ℕ) (s : Seed) (z : D) :=
  view (k.log2+s.a) z=view (k.log2+s.a) (s.r:D)

theorem row_view {k : ℕ} {z : D} (h : z∈places k) (b d : ℕ) :
    ∃ n : ℕ, view d (n:D)=view d z ∧ 2^b ∣ ways n k := by
  obtain ⟨p,hp⟩ := depth_exists _ (Nat.factorial_pos k)
  let i := p+b+d
  let n := (view i z).val
  have exactView : view i (n:D)=view i z := by
    rw [map_natCast]
    exact ZMod.natCast_zmod_val _
  refine ⟨n,coarsen (by unfold i;omega : d≤ i) exactView,?_⟩
  classical
  have root := (mem_roots (binary_monic k).ne_zero).mp (Multiset.mem_toFinset.mp h)
  have thru : view i ((binaryPolynomial k).eval (n:D))=view i 0 := by
    rw [←eval_map_apply,exactView,eval_map_apply,show (binaryPolynomial k).eval z=0 from root]
  have low := coarsen (by unfold i;omega : p+b≤ i) thru
  rw [eval_nat,cleared_at,map_zero,view_dvd] at low
  have y := strip_factor (q:=b) (n:=ways n k) (y:=0) hp (by simpa using low)
  exact Nat.modEq_zero_iff_dvd.mp y.symm

theorem cell_iff {k n : ℕ} {s : Seed} : Cell k s (n:D) ↔ Fits k s n := by
  rw [Cell,map_natCast,map_natCast,ZMod.natCast_eq_natCast_iff]
  rfl

theorem cell_word {k n : ℕ} {s : Seed} {z : D} (h : Cell k s z)
    {d : ℕ} (lo : k.log2+s.a ≤ d) (atN : view d (n:D)=view d z) : Fits k s n :=
  cell_iff.mp ((coarsen lo atN).trans h)

theorem cell_exists {k B c : ℕ} {z : D} (hk : 0<k)
    (ok : Window.Census.forest k B 0=some c) (root : z∈places k) :
    ∃ s∈seeds k B, Cell k s z := by
  obtain ⟨n,eq,d⟩ := row_view root B (k.log2+B)
  obtain ⟨s,mem,f⟩ := (complete hk ok).2.2 _ d
  obtain ⟨valid,low⟩ := (complete hk ok).1 _ mem
  have le : k.log2+s.a≤k.log2+B := Nat.add_le_add_left (valid.floor.trans low) _
  exact ⟨s,mem,(coarsen le eq.symm).trans (cell_iff.mpr f)⟩

theorem unique_in_cell {k : ℕ} {s : Seed} {z w : D} (hk : 0<k)
    (valid : Live k s) (rz : z∈places k) (rw : w∈places k)
    (hz : Cell k s z) (hw : Cell k s w) : z=w := by
  apply PadicInt.ext_of_toZModPow.mp
  intro b
  obtain ⟨x,qx,dx⟩ := row_view rz (s.v+b) (k.log2+s.a+b)
  obtain ⟨y,qy,dy⟩ := row_view rw (s.v+b) (k.log2+s.a+b)
  have fx := cell_word hz (Nat.le_add_right _ b) qx
  have fy := cell_word hw (Nat.le_add_right _ b) qy
  have e : x ≡ y [MOD 2^b] := matching hk valid fx fy
    ((Nat.modEq_zero_iff_dvd.mpr dx).trans (Nat.modEq_zero_iff_dvd.mpr dy).symm)
  rw [←coarsen (Nat.le_add_left _ _) qx,←coarsen (Nat.le_add_left _ _) qy,
    map_natCast,map_natCast,ZMod.natCast_eq_natCast_iff]
  exact e

theorem root_bound {k B c : ℕ} (hk : 0<k)
    (ok : Window.Census.forest k B 0=some c) :
    (places k).card ≤ (seeds k B).length := by
  classical
  have sel (z : D) : ∃ s, z∈places k → s ∈ seeds k B ∧ Cell k s z := by
    by_cases root : z∈places k
    · obtain ⟨s,mem,h⟩ := cell_exists hk ok root
      exact ⟨s,fun _ => ⟨mem,h⟩⟩
    · exact ⟨⟨0,0,0⟩,fun u => (root u).elim⟩
  choose f good using sel
  apply le_trans _ (List.toFinset_card_le _)
  apply card_le_card_of_injOn f (fun z hz => List.mem_toFinset.mpr (good z hz).1)
  intro x hx y hy e
  have first := (good x hx).2
  rw [e] at first
  exact unique_in_cell hk ((complete hk ok).1 _ (good y hy).1).1 hx hy first (good y hy).2

end Window.Roots
