import OddAndEven

namespace SplitTicket
open Window.K Window.Prefix Window.Warning Window.Meters
set_option maxRecDepth 65536
set_option exponentiation.threshold 8192
set_option maxHeartbeats 20000000

def ends : List ℕ := [
  14615061385391066045185059040423345483491891020374736912,
  210493022538091641865736658248039797050395432306461376545,
  107802497312641580891128514242708998399820993904779953218,
  171369204321242688289452194846478188466058674731889663107,
  385110142374736496265430434542635139145664871808739195140,
  191325198254184918574592133121698000493012616542843206149,
  162592785939866761879536388231197740659008920569795236870,
  188932336168165125612965580784682778466979976181719427079,
  15124802117593667722375838647302635206678159791381925896,
  2126365322759971866530194035950874815817961457581285385,
  47956707109531078414723505161939853213181721014564470794,
  149503619372634719984070947014511416132272380060554330123,
  261247957724791742794947000666720697665081969006955134988,
  21184001588520696716298742082427506547134987472230809613,
  94023686903331155099465777616442884240076316731321876494,
  330505762336521974415982065419715050053706419072820314127]

theorem full_cover :
    ∀ u ∈ List.range 16, ∃ z ∈ ends, z%16=u ∧ Window.Prefix.countAt z%2^184=0 := by
  decide +kernel

theorem closest {d n : ℕ} (cap : d≤184) (lo : ways n 16 % 2^d=0) :
    ∃ r ∈ ends,n%2^(4+d)=r%2^(4+d) := by
  obtain ⟨r,m,e,t⟩ := full_cover (n%16)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [countAt_eq] at t
  have h : 2^d ∣ ways r 16 :=
    (Nat.pow_dvd_pow 2 cap).trans (Nat.dvd_of_mod_eq_zero t)
  exact ⟨r,m,(Lift.compare 4 d n r e.symm).mp (lo.trans (Nat.mod_eq_zero_of_dvd h).symm)⟩

def target := 2^4200
def roof (h : ℕ) := target+2^(4200-h)
def low (n d : ℕ) := Fits 82 16 n 4200 ∧ target<ways n 16 ∧ ways n 16 % 2^d=0
def reads (n h d : ℕ) := low n d ∧ h≤4200 ∧ ways n 16 < roof h

theorem floor_edge : 16 < edge ∧ ways (edge-1) 16 < target ∧ target < ways edge 16 := by
  rw [←countAt_eq,←countAt_eq];decide +kernel
theorem at_edge {n : ℕ} (h : target < ways n 16) : edge≤n := by
  by_contra! e
  have a := ways_mono_runs 16 n (edge-1) (by omega)
  exact (h.trans_le a).not_ge floor_edge.2.1.le

theorem echo_iff {n h d : ℕ} (k : d≤4200) :
    (Fits 82 16 n 4200 ∧ Echo 16 (2^d) h n 4200) ↔ reads n h d := by
  have zero := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 k)
  constructor
  · rintro ⟨P,_,H,T,_,high,small,_⟩
    have pow : 2^h*2^(4200-h)=target := by rw [←pow_add,Nat.add_sub_of_le H]; rfl
    refine ⟨⟨P,T,(show ways n 16 % 2^d=2^4200%2^d from small).trans zero⟩,H,?_⟩
    have u := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (4200-h))).mp
      (show ways n 16 / 2^(4200-h) < 2^h+1 by rw [high];omega)
    rw [add_mul,one_mul,pow] at u
    exact u
  · rintro ⟨⟨P,T,L⟩,H,hi⟩
    have mul : 2^h * (ways n 16-target)<target := by
      have u : ways n 16 - target < 2^(4200-h) := by unfold roof at hi;omega
      exact (Nat.mul_lt_mul_of_pos_left u (Nat.two_pow_pos h)).trans_eq
        (by rw [←pow_add,Nat.add_sub_of_le H];rfl)
    obtain ⟨a,b⟩ := high_digits H T mul
    refine ⟨P,floor_edge.1.trans_le (at_edge T),H,T,a,b,L.trans zero.symm,?_⟩
    intro x
    obtain ⟨_,t,e⟩ := (power_iff ..).mp x
    rw [e,Nat.log2_two_pow] at a
    exact T.ne (by rw [e,a];rfl)

def ok (m : Model) :=
  let v := Window.Prefix.countAt m.row
  (m.d ≤ m.thru) && (m.thru ≤ 184) && (m.h < 4200) &&
  (target < v) && (v < roof m.h) && (roof (m.h+1) ≤ v) &&
  (v%107147677900122307955347471 == target%107147677900122307955347471) &&
  (v%2^m.thru == 0) && key m && apart (modulus m.d) (m.row-edge) (A m ends) (B m)

theorem exact_read {m : Model} (valid : ok m = true) {d : ℕ}
    (lo : m.d ≤ d) (hi : d ≤ m.thru) :
    reads m.row m.h d ∧ (∀ n, low n d → m.row ≤ n) ∧
    ∀ h, (∃ n, reads n h d) ↔ h≤m.h := by
  simp only [ok,countAt_eq,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at valid
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,cap⟩,H⟩,T⟩,u⟩,v⟩,prime⟩,back⟩,K⟩,apartOK⟩ := valid
  have L : low m.row d := by
    refine ⟨combined.mpr ?_,T,Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow _ hi).trans
      (Nat.dvd_of_mod_eq_zero back))⟩
    rw [first_sixteen.2.2.1]
    exact prime
  have first (n : ℕ) (e : low n d) : m.row ≤ n := by
    obtain ⟨r,w,t⟩ := closest (d:=m.d) (by omega) (n:=n)
      (Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow 2 lo).trans (Nat.dvd_of_mod_eq_zero e.2.2)))
    exact distance e.1 (at_edge e.2.1) w t K apartOK
  refine ⟨⟨L,H.le,u⟩,first,?_⟩
  intro h
  constructor
  · rintro ⟨n,e,_,lt⟩
    by_contra! bad
    have small : roof h ≤ roof (m.h+1) :=
      Nat.add_le_add_left (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 4200-h ≤ 4200-(m.h+1))) _
    exact lt.not_ge (small.trans (v.trans (ways_mono_runs 16 _ _ (first _ e))))
  · intro le
    have near : roof m.h ≤ roof h :=
      Nat.add_le_add_left (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 4200-m.h ≤ 4200-h)) _
    exact ⟨_,L,le.trans H.le,u.trans_le near⟩

end SplitTicket
