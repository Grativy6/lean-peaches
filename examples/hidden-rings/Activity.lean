import Align
import Movie

/- The least-size plan touches only blocks containing a repeated
   input. All records within an affected block are identical even
   at the higher date precision. -/
noncomputable section
namespace Activity
open Finset Watch GapWord Calendar WindowPeriod WindowSwap WindowDeal
variable {n k c b : ℕ} {p : Word} (l : c≤n) (g : late (n+2) c) (odd : (n+2)%2=1)

theorem occupied (p : Word) (t : p.length=n) (z : transfer l g odd p≠0) :
    ∃ e, ∃ q ∈ block n c (tag (n-c) p), Partners.repeated n e q := by
  let d := tag (n-c) p
  have r : p∈block n c d := inside.mpr ⟨t,rfl⟩
  have a := ready l g odd d
  rw [on_block l g odd r] at z
  have e : 0<(policy l g odd d).1.card := by
    by_contra! y
    have q := card_eq_zero.mp (Nat.eq_zero_of_le_zero y)
    have u := card_eq_zero.mp (a.equal.symm.trans (Nat.eq_zero_of_le_zero y))
    simp [q,u] at z
  rw [a.exact_size,lt_max_iff] at e
  rcases e with e|e
  · obtain ⟨q,h⟩ := card_pos.mp e
    exact ⟨false,q,marked.mp h⟩
  obtain ⟨q,h⟩ := card_pos.mp e
  exact ⟨true,q,marked.mp h⟩

def box (n k b : ℕ) (d : Key) := (Masks.words n).filter (fun p => record b (n-k) p=d)

theorem box_iff {d : Key} :
    p ∈ box n k b d ↔ p.length=n ∧ record b (n-k) p=d := by
  simp [box,Masks.membership]

theorem constant (le : k≤n) (v : c≤k)
    (width : ∀ d, 2≤d → d<n+2 → d∣n+2 → c+b*d≤k)
    {d : Tag} (x : p∈block n c d) (z : transfer l g odd p≠0)
    {q : Word} (y : q∈block n c d) :
    record (b+1) (n-k) p=record (b+1) (n-k) q := by
  obtain ⟨a,u⟩ := inside.mp x
  obtain ⟨m,f⟩ := inside.mp y
  obtain ⟨e,r,h,rpt⟩ := occupied l g odd p a z
  obtain ⟨sz,t⟩ := inside.mp h
  have room := Align.busy sz le v width rpt
  rw [Align.common t le v] at room
  exact Align.split_record a m le v (u.trans f.symm) room

theorem net (le : k≤n) (v : c≤k)
    (width : ∀ d, 2≤d → d<n+2 → d∣n+2 → c+b*d≤k) (d : Key) :
    (∑ p ∈ box n k (b+1) d, transfer l g odd p)=0 := by
  let S := box n k (b+1) d
  have ok : ∀ p ∈ S, tag (n-c) p ∈ S.image (tag (n-c)) :=
    fun _ a => mem_image_of_mem _ a
  rw [← sum_fiberwise_of_maps_to ok]
  apply sum_eq_zero
  intro t _
  let V := {p ∈ S | tag (n-c) p=t}
  by_cases a : ∀ p ∈ V, transfer l g odd p=0
  · exact sum_eq_zero a
  push Not at a
  obtain ⟨p,h,z⟩ := a
  obtain ⟨q,x⟩ := mem_filter.mp h
  obtain ⟨sz,i⟩ := box_iff.mp q
  have hp : p∈block n c t := inside.mpr ⟨sz,x⟩
  have same : V=block n c t := by
    ext u
    rw [show V={p ∈ S | tag (n-c) p=t} from rfl,mem_filter]
    refine ⟨fun m => inside.mpr ⟨(box_iff.mp m.1).1,m.2⟩,?_⟩
    intro y
    obtain ⟨r,j⟩ := inside.mp y
    exact ⟨box_iff.mpr ⟨r,(constant l g odd le v width hp z y).symm.trans i⟩,j⟩
  change (∑ p ∈ V, transfer l g odd p)=0
  rw [same,even]

end Activity
