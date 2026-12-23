import Branch
noncomputable section
namespace Window.Derivative
open scoped Classical
open Window.Settling Window.Roots Window.Missing Window.Samples Finset

variable {k p s c d L : ℕ} {xs : List Seed} {z : D}

-- A finite certificate also accepted at modest precision.
structure Surveyed (k p s c : ℕ) (xs : List Seed) : Prop where
  pos : 0<k
  cap : k<2*2^p
  readings : xs.all (valid k p s)=true
  cost : ∀ x∈xs, x.2≤c
  reach : support k (p+s) c 0=proj xs (p+s)
  same : (locations k (p+s)).card=(places k).card
  enough : xs.toFinset.card=(places k).card

def record (k b : ℕ) (z : D) : Seed := (addr b z,height k z+b-fee k)
def costOf (k b : ℕ) (x : Seed) := fee k+x.2-b

theorem Surveyed.holds (ok : Surveyed k p s c xs) (root : z∈places k) :
    ∃ v, (addr (p+s) z,v)∈xs ∧ Stable k p s (addr (p+s) z) v := by
  have h : addr (p+s) z∈support k (p+s) c 0 :=
    read_back _ _ (mem_image.mpr ⟨_,root,rfl⟩)
  rw [ok.reach] at h
  obtain ⟨⟨r,v⟩,mem,e⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  obtain ⟨bound,t,_⟩ := valid_iff.mp (List.all_eq_true.mp ok.readings _ mem)
  change r%2^(p+s)=_ at e
  change r<2^(p+s) at bound
  rw [Nat.mod_eq_of_lt bound] at e
  subst r
  exact ⟨v,mem,t⟩

theorem Surveyed.ready (ok : Surveyed k p s c xs) : Ready k p s c := by
  refine ⟨ok.pos,ok.cap,?_,(distinct_iff k _).mp ok.same,?_⟩
  · apply (no_extras ok.pos _ _ 0).mp
    apply Eq.symm
    apply eq_of_subset_of_card_le (read_back _ _)
    rw [ok.reach,ok.same,←ok.enough,proj,List.toFinset_map]
    exact card_image_le
  · intro z r
    obtain ⟨v,mem,t⟩ := ok.holds r
    exact ⟨v,ok.cost _ mem,t⟩

theorem Surveyed.each (ok : Surveyed k p s c xs) (root : z∈places k) :
    record k (p+s) z∈xs.toFinset ∧ costOf k (p+s) (record k (p+s) z)=height k z := by
  obtain ⟨v,mem,t⟩ := ok.holds root
  have eq := price ok.cap ok.pos root t
  rw [record,eq,Nat.add_sub_cancel_left,List.mem_toFinset]
  exact ⟨mem,by unfold costOf;dsimp;omega⟩

theorem Surveyed.table (ok : Surveyed k p s c xs) :
    (places k).image (record k (p+s))=xs.toFinset := by
  have f : Set.InjOn (record k (p+s)) (places k) :=
    fun _ a _ b eq => card_image_iff.mp ok.same a b (congrArg Prod.fst eq)
  refine eq_of_subset_of_card_le ?_ (by rw [card_image_of_injOn f,ok.enough])
  intro x h
  obtain ⟨_,mem,rfl⟩ := mem_image.mp h
  exact (ok.each mem).1

theorem Surveyed.maximum (ok : Surveyed k p s c xs) :
    peak k=xs.toFinset.sup (costOf k (p+s)) := by
  rw [←ok.table,Finset.sup_image]
  exact sup_congr rfl fun _ h => (ok.each h).2.symm

theorem Surveyed.sum (ok : Surveyed k p s c xs) (f : ℕ → ℕ) :
    (∑ z∈places k, f (height k z)) = ∑ x∈xs.toFinset, f (costOf k (p+s) x) := by
  rw [←ok.table,sum_image]
  · exact sum_congr rfl fun _ h => congrArg f (ok.each h).2.symm
  · exact fun _ a _ b eq => card_image_iff.mp ok.same a b (congrArg Prod.fst eq)

theorem Surveyed.profile (ok : Surveyed k p s c xs) (j : ℕ) :
    priceIs k j=(xs.toFinset.filter (fun x => costOf k (p+s) x=j)).card := by
  rw [priceIs,card_filter,card_filter]
  exact ok.sum (fun i => if i=j then 1 else 0)

theorem Surveyed.output (ok : Surveyed k p s c xs) (paid : c≤d) (wide : p+s≤L) (N : ℕ) :
    (support k L d N).card = ∑ x∈xs.toFinset, 2^(L-(p+s+(d-x.2))) := by
  rw [ok.ready.count paid wide N]
  have eq := ok.sum (fun j => 2^(L-(fee k+d-j)))
  refine eq.trans (sum_congr rfl ?_)
  intro x h
  have u := (ok.cost x (List.mem_toFinset.mp h)).trans paid
  obtain ⟨z,rz,e⟩ := mem_image.mp (ok.table.symm ▸ h : x∈(places k).image (record k (p+s)))
  obtain ⟨v,_,t⟩ := ok.holds rz
  have rel := price ok.cap ok.pos rz t
  rw [←e,record,rel,Nat.add_sub_cancel_left] at u ⊢
  simp only [costOf] at u ⊢
  rw [show fee k+d-(fee k+v-(p+s))=p+s+(d-v) by omega]

end Window.Derivative
