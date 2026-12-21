import CommonFuture

/- A quantifier exchange. If each crew member can separately see
   all the same records in a successful design, a single design
   keeps the joint law of all their observations, path by path.
   This does not hold for arbitrary ways of observing a history. -/
noncomputable section
namespace ManyEyes
open GapWord Hidden Pattern Masks Finset TwoEnds Watch WindowPeriod CommonCut
open Coalition Redirect Actual HiddenPolicy Continuations
variable {n k D : ℕ} {w : Rates} {μ : Tree} {S : Crew}

theorem charged (h : watches k μ w) (l : k≤n) (u : Word) (d : Tag) :
    (∑ p ∈ block n k d, μ (u++p))=∑ p ∈ block n k d, weight w (u++p) := by
  rcases d with ⟨v,r,f⟩
  by_cases g : v.length+k=n
  · rw [block_eq g,sum_image,sum_image]
    · simpa only [List.append_assoc] using h (u++v) r f
    · exact fun _ _ _ _ e => List.append_cancel_left e
    exact fun _ _ _ _ e => List.append_cancel_left e
  have empty : block n k (v,r,f)=∅ := by
    apply eq_empty_of_forall_notMem
    intro p a
    obtain ⟨x,y⟩ := inside.mp a
    have z : p.take (n-k)=v := congrArg Prod.fst y
    have m := congrArg List.length z
    rw [List.length_take] at m
    omega
  rw [empty,sum_empty,sum_empty]

theorem combine (l : k≤n) (h : watches k μ w)
    (before : ∀ p : Word, p.length≤n → μ p=weight w p)
    (local_eq : ∀ {p q : Word} {d}, p∈block n k d → q∈block n k d →
      ∀ u : Word, μ (u++p)≠weight w (u++p) →
        Coalition.same S (u.length+n) (u++p) (u++q)) :
    pooled S μ w := by
  intro t f test
  by_cases e : t≤n
  · exact sum_congr rfl fun p m =>
      before p (((membership _ _).mp (mem_filter.mp m).1).le.trans e)
  rw [sum_filter,sum_filter,← Nat.add_sub_of_le (show n≤t by omega),
    Camera.split_sum n (t-n),Camera.split_sum n (t-n)]
  apply sum_congr rfl
  intro u a
  have len : u.length+n=t := by rw [(membership _ _).mp a];omega
  have into : ∀ p∈words n, tag (n-k) p∈(words n).image (tag (n-k)) :=
    fun _ m => mem_image_of_mem _ m
  rw [← sum_fiberwise_of_maps_to into,← sum_fiberwise_of_maps_to into
    (fun p => if f (u++p) then weight w (u++p) else 0)]
  apply sum_congr rfl
  intro d _
  by_cases off : ∀ p∈block n k d, μ (u++p)=weight w (u++p)
  · exact sum_congr rfl fun p m => by rw [off p m]
  push Not at off
  obtain ⟨p,x,z⟩ := off
  have const (q : Word) (y : q∈block n k d) : f (u++p)=f (u++q) := by
    have g := local_eq x y u z
    rw [len] at g
    exact test _ _ (by rw [List.length_append,(inside.mp x).1,len])
      (by rw [List.length_append,(inside.mp y).1,len]) g
  cases eq : f (u++p)
  · exact sum_congr rfl fun q m => by rw [← const _ m,eq]; rfl
  refine (sum_congr rfl fun q m => ite_eq_left ((const _ m).symm.trans eq)).trans ?_
  exact (charged h l u d).trans
    (sum_congr rfl fun q m => (ite_eq_left ((const _ m).symm.trans eq)).symm)

theorem master (a : present w (n+1) D) (comp : ¬Nat.Prime (n+2))
    (odd : (n+2)%2=1) :
    ∃ μ, compatible n w (n+1) D μ ∧ reads (n+2) μ ∧ pooled (solo n w D) μ w ∧
      ∀ p : Word, p.length≤n → μ p=weight w p := by
  obtain ⟨l,g⟩ := ready comp odd
  have h := WindowDeal.sound l g odd
  have f := Movie.same h l (WindowDeal.even l g odd) w
  exact ⟨_,⟨keeps a.1 h,Redirect.units h a.2.1,split_works h a.2.2.2⟩,
    Movie.avoids h (WindowDeal.reject l g odd) w,
    combine l f (past h) (CommonFuture.together a comp l g odd),past h⟩

theorem pooling (a : present w (n+1) D) :
    possible S n w D ↔ design n w (n+1) D ∧ ∀ k m, S k m → 0<m → solo n w D k m := by
  refine ⟨necessary a,?_⟩
  rintro ⟨g,all⟩
  by_cases prime : Nat.Prime (n+2)
  · exact ⟨_,regular a (by omega),(Quantifiers.canonical_read a (by omega)).mpr prime,
      fun _ _ _ => rfl⟩
  have z := (design_iff.mp g).2.2
  have odd := z.resolve_left (fun e => prime (e.symm ▸ Nat.prime_two))
  obtain ⟨μ,cert,r,v,_⟩ := master a prime odd
  exact ⟨μ,cert,r,fewer all v⟩

end ManyEyes
