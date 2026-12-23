import AllNineteen
import SharedBudget
noncomputable section
namespace Window.Prefix
open Window.K Window.Warning Window.Exponents Finset

open Window.Meters Window.Growing
variable {Q L n k f d m b a r t x q p i j u w N z : ℕ}
variable {S : Finset ℕ}
variable {c h W : ℕ}

def bank (Q k : ℕ) := (primes Q k).prod id

theorem odd_bank (hk : 2≤k) : Odd (bank Q k) := by
  apply Nat.coprime_two_left.mp
  apply Nat.coprime_prod_right_iff.mpr
  intro q h
  obtain ⟨p,lo,_⟩ := prime_key.mp h
  exact Nat.coprime_two_left.mpr (p.odd_of_ne_two (by omega))

theorem combined :
    Fits Q k n b ↔ ways n k ≡ 2^b [MOD bank Q k] := by
  have co : (primes Q k).toList.Pairwise Nat.Coprime := by
    apply (primes Q k).nodup_toList.pairwise_of_forall_ne
    intro x u y v ne
    exact (Nat.coprime_primes (prime_key.mp (mem_toList.mp u)).1
      (prime_key.mp (mem_toList.mp v)).1).mpr ne
  constructor
  · intro good
    unfold bank
    rw [show (∏ q∈primes Q k, id q)=(primes Q k).toList.prod from
          (prod_toList (primes Q k)).symm]
    apply (Nat.modEq_list_prod_iff co).mpr
    intro i
    obtain ⟨g,lo,hi⟩ := prime_key.mp (mem_toList.mp (List.get_mem _ i))
    exact good g lo hi
  intro same q g lo hi
  exact same.of_dvd (dvd_prod_of_mem id (prime_key.mpr ⟨g,lo,hi⟩))

/-- One row for every prime and both ends. A different split may select another row. -/
def Imitates (Q k b W : ℕ) :=
  ∀ L d : ℕ, L+d≤W → ∃ n, Fits Q k n b ∧ Echo k (2^d) L n b

theorem same_budget (hk : 2≤k) :
    Imitates Q k b W ↔ Covers k (bank Q k) b W := by
  have cp (d : ℕ) := (Nat.coprime_two_left.mpr (odd_bank (Q:=Q) hk)).pow_left d
  constructor
  · intro dat i j size
    obtain ⟨n,tests,late,lo,gt,len,high,low,off⟩ := dat i j size
    exact ⟨n,late,lo,gt,len,high,(Nat.modEq_and_modEq_iff_modEq_mul (cp j)).mp
      ⟨low,combined.mp tests⟩,off⟩
  intro dat i j size
  obtain ⟨n,late,lo,gt,len,high,v,off⟩ := dat i j size
  obtain ⟨low,tests⟩ := (Nat.modEq_and_modEq_iff_modEq_mul (cp j)).mpr v
  exact ⟨n,combined.mpr tests,late,lo,gt,len,high,low,off⟩

theorem quiet_iff (hk : 2≤k) (room : W+charge k (bank Q k)≤b/k) :
    Imitates Q k b W ↔ feasible Q k b := by
  rw [same_budget hk,low_budget (by omega) (odd_bank hk) room,←shared_iff hk]
  exact exists_congr fun _ => combined.symm

def Speed (Q k m r a h : ℕ) :=
  ∃ o t c : ℕ, 0<t ∧ ∀ j : ℕ, (o+t*j)%m=r ∧
    Imitates Q k (o+t*j) (a*(o+t*j)/h-c)

theorem on_path (hk : 2≤k) (pm : 0<m) (den : 0<h)
    (rate : a*k≤h) (seen : Reaches Q k m r) : Speed Q k m r a h := by
  obtain ⟨x,c,good,eq⟩ := seen
  let u := bank Q k
  let D := charge k u
  have odd : Odd u := odd_bank hk
  have pk : 0<k := by omega
  let t := m*u.totient
  have pt : 0<t := Nat.mul_pos pm (Nat.totient_pos.mpr odd.pos)
  refine ⟨c+t*(k*D),t,D,pt,?_⟩
  intro j
  rw [Nat.add_assoc,←Nat.mul_add]
  let b := c+t*(k*D+j)
  have first : b ≡ c [MOD m] :=
    Nat.add_modEq_left_iff.mpr ((dvd_mul_right m u.totient).trans (dvd_mul_right _ _))
  have per : b ≡ c [MOD u.totient] :=
    Nat.add_modEq_left_iff.mpr ((dvd_mul_left u.totient m).trans (dvd_mul_right _ _))
  have enough : D≤b/k := by
    apply (Nat.le_div_iff_mul_le pk).mpr
    have := Nat.le_mul_of_pos_left (k*D+j) pt
    rw [Nat.mul_comm D]
    unfold b;omega
  have amt : a*b/h≤b/k := by
    apply (Nat.le_div_iff_mul_le pk).mpr
    apply Nat.le_of_mul_le_mul_left _ den
    have v := Nat.mul_le_mul_right k (Nat.div_mul_le_self (a*b) h)
    have w := Nat.mul_le_mul_right b rate
    nlinarith only [v,w]
  refine ⟨(show b%m=c%m from first).trans eq,?_⟩
  apply (quiet_iff (Q:=Q) (k:=k) (b:=b) (W:=a*b/h-D) hk
    (by change a*b/h-D+D≤b/k;omega)).mpr
  apply row_exists (n:=x)
  apply combined.mpr
  exact (combined.mp good).trans (roll (Nat.ModEq.pow_totient
    (Nat.coprime_two_left.mpr odd)) per).symm

theorem first_label (s : Speed Q k m r a h) : Reaches Q k m r := by
  obtain ⟨o,t,c,_,p⟩ := s
  obtain ⟨e,w⟩ := p 0
  obtain ⟨n,tests,_⟩ := w 0 0 (by omega)
  exact ⟨n,_,tests,e⟩

end Window.Prefix
