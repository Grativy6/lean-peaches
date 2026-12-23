import LastPlace
namespace Window.Missing
open Window.Warning Window.K Window.Address Finset

-- A match on the first nine digits triggers a single extra question.
-- Skip the next 81 places. None is reserved for row 93.
def select (w : ℕ) (read : Unit → Bool) : Option ℕ :=
  if w=word9 93 then
    if read ()=testBit90 93 then none else some w
  else some w

def label (n : ℕ) := select (word9 n) (fun _ => testBit90 n)

theorem skip {w : ℕ} (miss : w≠word9 93) (read : Unit → Bool) :
    select w read=some w := by simp [select,miss]

theorem special : label 93=none := by simp [label,select]

theorem deep_label {n : ℕ} (high : 2^93 ∣ ways n 46) : label n=some (word9 n) := by
  by_cases e : word9 n=word9 93
  · have t := forced_bit high e
    simp only [label,select,ite_eq_left e,ite_eq_right t]
  · exact skip e _

theorem identifies {n r : ℕ} (x : Extra n 46) (y : Extra r 46)
    (e : label n=label r) : n=r := by
  by_cases p : n=93
  · by_cases q : r=93
    · exact p.trans q.symm
    · rw [p,special,deep_label (other_power ⟨y,q⟩)] at e
      contradiction
  by_cases q : r=93
  · rw [q,special,deep_label (other_power ⟨x,p⟩)] at e
    contradiction
  rw [deep_label (other_power ⟨x,p⟩),deep_label (other_power ⟨y,q⟩)] at e
  exact nine ⟨x,p⟩ ⟨y,q⟩ (Option.some.inj e)

-- The price of mere additional low-order precision can be much larger.
-- This characterization includes every row passing the divisibility
-- test. It asserts no lower bound on the subset of actual hits.
def CanTell (L d N : ℕ) :=
  ∃ read : ℕ → Bool, ∀ n, n=93 ∨ (N≤n ∧ 2^d ∣ ways n 46) →
    (read (seen 23 (Scale.free 23) L n)=true ↔ n=93)

theorem tell_iff (L d N : ℕ) (lo : 93≤d) : CanTell L d N ↔ 91≤L := by
  constructor
  · rintro ⟨f,ok⟩
    by_contra! low
    obtain ⟨n,nl,h,e⟩ := (until46 L d (max N 94) lo).mpr (by omega)
    have first := (ok 93 (Or.inl rfl)).mpr rfl
    have other := (ok n (.inr ⟨by omega,h⟩)).mp (e.symm ▸ first)
    omega
  · intro l
    refine ⟨fun w => decide (w=seen 23 (Scale.free 23) L 93),?_⟩
    intro n elig
    rw [decide_eq_true_eq]
    refine ⟨fun same => ?_,fun e => by rw [e]⟩
    rcases elig with eq|⟨ng,h⟩
    · exact eq
    · have := (until46 L d N lo).mp ⟨n,ng,h,same⟩
      omega

noncomputable def catalogue (d N : ℕ) :=
  insert (none : Option ℕ) ((words 23 9 d N).image some)

theorem catalogue_iff {d N : ℕ} (lo : 93≤d) (w : Option ℕ) :
    w ∈ catalogue d N ↔ ∃ n, (n=93 ∨ (N≤n ∧ 2^d ∣ ways n 46)) ∧ label n=w := by
  constructor
  · intro h
    rcases mem_insert.mp h with eq|mem
    · exact ⟨93,.inl rfl,special.trans eq.symm⟩
    obtain ⟨v,u,rfl⟩ := mem_image.mp mem
    obtain ⟨n,g,a,rfl⟩ := (words_iff (by decide : 23%2=1)).mp u
    exact ⟨n,.inr ⟨g,a⟩,deep_label (lowers _ lo a)⟩
  · rintro ⟨n,p,rfl⟩
    rcases p with rfl|⟨g,a⟩
    · rw [special]
      exact mem_insert_self _ _
    rw [deep_label (lowers _ lo a)]
    exact mem_insert_of_mem (mem_image_of_mem _ ((words_iff (by decide : 23%2=1)).mpr ⟨n,g,a,rfl⟩))

theorem forty_five (d N : ℕ) (lo : 93≤d) : (catalogue d N).card=45 := by
  rw [catalogue,card_insert_of_notMem (by simp),card_image_of_injective _ (Option.some_injective _),
    same_count (by decide : 23%2=1),show 2*23=46 by rfl,(drop46 _ _).mpr (by omega)]

theorem all_labels (s : Finset ℕ) (h : ∀ n∈s, Extra n 46) :
    (s.image label).card=s.card ∧ s.card≤45 := by
  have inj : Set.InjOn label s := fun n a r b e => identifies (h n a) (h r b) e
  have sub : s.image label ⊆ catalogue 93 0 := by
    intro i hi
    obtain ⟨n,p,rfl⟩ := mem_image.mp hi
    rw [catalogue_iff (by decide)]
    by_cases eq : n=93
    · exact ⟨n,.inl eq,rfl⟩
    exact ⟨n,.inr ⟨Nat.zero_le _,other_power ⟨h _ p,eq⟩⟩,rfl⟩
  have same := card_image_of_injOn inj
  exact ⟨same,same.symm.trans_le ((card_le_card sub).trans_eq (forty_five 93 0 le_rfl))⟩

end Window.Missing
