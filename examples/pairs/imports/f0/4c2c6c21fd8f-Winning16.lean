import Lone16
namespace Window.Cuts

def low (xs : Sheet) (x : ℕ) := if x∈xs then 1+x else 80+x
def raise (y x : ℕ) := if x=y then 2000 else x+1
def sale (y x : ℕ) := if x=y then 1 else
  if x∈[1,16,49,64,32,33] then 40+x else 120+x

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem fixed_five : (proofAt (low a4) a && proofAt (low b4) b &&
    proofAt (low c4) c && proofAt (raise 16) r16 && proofAt (raise 49) s16) = true := by
  decide +kernel

theorem reduced : posts.all (fun x=>proofAt (sale x) (repeated x)) = true := by
  decide +kernel

theorem pure_possible (xs : Sheet) (m : xs∈pool) : possible xs := by
  have h := fixed_five
  simp only [Bool.and_eq_true_iff] at h
  obtain ⟨⟨⟨⟨p,q⟩,r⟩,s⟩,t⟩ := h
  have a0 := m
  simp only [pool,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at m
  rcases m with (rfl|rfl|rfl|rfl|rfl)|⟨x,u,rfl⟩
  · exact earn a0 p
  · exact earn a0 q
  · exact earn a0 r
  · exact earn a0 s
  · exact earn a0 t
  · exact earn a0 (List.all_eq_true.mp reduced x u)

theorem iff_pure (xs : Sheet) : possible xs ↔ sameKey xs := by
  constructor
  · rintro ⟨_,_,d⟩
    exact attained d
  · rintro ⟨ys,m,e⟩
    exact extend _ e (pure_possible _ m)

theorem count_lone : exactCount possible 61 := by
  have nd : apart pool := unique (by decide +kernel)
  refine ⟨(pool.map bag).toFinset,?_,?_⟩
  · rw [List.toFinset_card_of_nodup nd,List.length_map]
    decide +kernel
  · intro xs
    rw [iff_pure,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨ys,m,e⟩
      exact ⟨_,m,(Multiset.coe_eq_coe.mp e).symm⟩
    · rintro ⟨ys,m,e⟩
      exact ⟨_,m,Multiset.coe_eq_coe.mpr e.symm⟩

end Window.Cuts
