import Attain

namespace Ladder
open ExactCut Mixed MissingReply

def optimal (m n g : ℕ) :=
  times (pattern m n) (g/(2*m-5)) ++ times (inward m) (g%(2*m-5))

theorem repeated (m n : ℕ) (hm : 4 ≤ m) (even : m=2*n+2) (g : ℕ) :
    distance m g (optimal m n g) ∧ (optimal m n g).length = 4*g ∧
      endCount m (optimal m n g) = g-g/(2*m-5) := by
  have iw := inward_shape (by omega : 3 ≤ m)
  have good : distance m 1 (inward m) :=
    (distance_iff (e:=0) (f:=0)).mp (Mixed.sufficient (by omega) iw.rule)
  have pack := pattern_ok hm even
  have l := size_pattern hm even
  let d := 2*m-5
  let k := g/d
  let r := g%d
  have eq : d*k+r = g := Nat.div_add_mod g d
  have one : endCount m (inward m) = 1 := by unfold endCount; rw [iw.one,iw.far]
  have cost : endCount m (pattern m n) + 1 = d := by rw [pack.2];unfold d;omega
  change distance m g (times (pattern m n) k ++ times (inward m) r) ∧ _
  constructor
  · have t := Mixed.join (repeat_distance pack.1 k) (repeat_distance good r)
    rwa [one_mul,show (2*m-5)*k+r = g from eq] at t
  constructor
  · rw [optimal,List.length_append,length_times,length_times,l]
    change 4*d*k+4*r=4*g
    rw [Nat.mul_assoc,←Nat.mul_add,eq]
  change endCount m (times (pattern m n) k ++ times (inward m) r) = g-k
  unfold endCount at *
  rw [List.count_append,List.count_append,count_times,count_times,count_times,count_times,
    add_add_add_comm,←Nat.add_mul,←Nat.add_mul,one,one_mul]
  rw [←cost,Nat.add_mul,one_mul] at eq
  omega

/-- Fewest end questions among *all* shortest schedules. -/
theorem best {m n : ℕ} (hm : 4 ≤ m) (even : m=2*n+2) (e f : ℕ) :
    IsLeast {k | ∃ xs, solves m (m+1) xs e f ∧ xs.length = 4*gap e f ∧
      endCount m xs = k} (gap e f - gap e f/(2*m-5)) := by
  obtain ⟨ok,l,c⟩ := repeated m n hm even (gap e f)
  refine ⟨⟨_,distance_iff.mpr ok,l,c⟩,?_⟩
  rintro _ ⟨xs,w,len,rfl⟩
  exact lower hm even (necessary hm w len)

theorem six (e f : ℕ) :
    IsLeast {k | ∃ xs, solves 16 17 xs e f ∧ xs.length = 4*gap e f ∧
      xs.count 1 + xs.count 64 = k} (gap e f-gap e f/27) :=
  best (m:=16) (n:=7) (by decide) (by decide) e f

theorem first_saving : solves 16 17 (pattern 16 7) 0 13 ∧
    (pattern 16 7).length = 108 ∧ endCount 16 (pattern 16 7) = 26 := by
  have t := pattern_ok (m:=16) (n:=7) (by decide) (by decide)
  exact ⟨distance_iff.mpr t.1, size_pattern (m:=16) (n:=7) (by decide) (by decide), t.2⟩
end Ladder
