import FullReturn
namespace Window.Address
open Window.K Window.Warning

def Valid (m t L s : ℕ) (p : ℕ × ℕ × ℕ) :=
  let (w,r,e) := p
  let lo := (along r (2*m)).2
  let hi := (along (r+2^(4+s)) (2*m)).2
  decide (e≤s ∧ seen m t L r = w ∧ 2^(s+e) ∣ lo ∧
    (hi-lo)%2^(s+e+1)=2^(s+e))

def Words (m t L : ℕ) (book : List ℕ) (d N : ℕ) :=
  ∀ w, w∈book ↔ ∃ n, N≤n ∧ 2^d ∣ ways n (2*m) ∧ seen m t L n=w

variable {m a t L s d N : ℕ} {entries : List (ℕ × ℕ × ℕ)} {book : List ℕ}

theorem realizes (h : Resolves m a t) (hi : 2*m<2*2^4) (enough : a+L≤4+s)
    (ok : entries.all (Valid m t L s)=true) (N d : ℕ)
    {w : ℕ} (mem : w∈entries.map Prod.fst) :
    ∃ n, N≤n ∧ 2^d ∣ ways n (2*m) ∧ seen m t L n=w := by
  obtain ⟨⟨z,r,e⟩,inList,eq⟩ := List.mem_map.mp mem
  change z=w at eq
  have g := List.all_eq_true.mp ok _ inList
  simp only [Valid,decide_eq_true_eq] at g
  obtain ⟨lo,x,y,f⟩ := g
  have reg : Regular (2*m) 4 s e r := (regular_iff _ _ _ _ _).mpr ⟨y,f⟩
  obtain ⟨n,ln,grid,c⟩ := any_precision hi lo reg d N
  exact ⟨n,ln,c,(digit_address h (clip grid enough)).trans (x.trans eq)⟩

def Packs (m t L d N bits : ℕ) :=
  ∃ send : ℕ → Fin (2^bits), ∃ read : Fin (2^bits) → ℕ,
    ∀ n, N≤n → 2^d ∣ ways n (2*m) → read (send n)=seen m t L n

theorem pack_iff (words : Words m t L book d N) (uniq : book.Nodup) (bits : ℕ) :
    Packs m t L d N bits ↔ book.length≤2^bits := by
  constructor
  · rintro ⟨send,read,roundtrip⟩
    have all (i : Fin book.length) : ∃ n,
        N≤n ∧ 2^d ∣ ways n (2*m) ∧ seen m t L n=book.get i :=
      (words _).mp (List.get_mem _ _)
    choose pick valid using all
    apply WispCapacity.capacity (fun i => send (pick i))
    intro i j e
    have a := roundtrip _ (valid i).1 (valid i).2.1
    have b := roundtrip _ (valid j).1 (valid j).2.1
    exact (List.nodup_iff_injective_get.mp uniq) ((valid i).2.2.symm.trans
      (a.symm.trans ((congrArg read e).trans (b.trans (valid j).2.2))))
  · intro room
    let send := fun n => (⟨book.idxOf (seen m t L n)%2^bits,
      Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2^bits))
    refine ⟨send,fun k => book[k.val]?.getD 0,?_⟩
    intro n lo ok
    have mem := (words _).mpr ⟨n,lo,ok,rfl⟩
    have it := List.idxOf_lt_length_iff.mpr mem
    simp only [send,Nat.mod_eq_of_lt (it.trans_le room),List.getElem?_eq_getElem it,
      List.getElem_idxOf it,Option.getD_some]

theorem trim_word (words : Words m t L book d N) {n : ℕ}
    (h : 2^d ∣ ways n (2*m)) (big : N≤n) :
    book[book.idxOf (seen m t L n)]?=some (seen m t L n) := by
  have mem := (words _).mpr ⟨n,big,h,rfl⟩
  have it := List.idxOf_lt_length_iff.mpr mem
  rw [List.getElem?_eq_getElem it,List.getElem_idxOf it]

end Window.Address
