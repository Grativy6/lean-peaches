import EveryDepth
open Stripes Stripes.Reentry Stripes.Continue Window.Settling
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option Elab.async false

namespace OneDepth

def eqN (a b : Nat) := a = b
def neN (a b : Nat) := a ≠ b
def leN (a b : Nat) := a ≤ b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def allN (f : Nat → Prop) := ∀ i, f i
def payment (k q : Nat) := loss (cleared k) 138 q
def prediction (k q : Nat) : Nat :=
  if (if q < 14 then earlyTest k q else lateTest k q) then 2 else 0
def agrees (p k l : Nat) := k%2^p=l%2^p
def reflects (k l : Nat) := (k+l)%512=137
def cut (k : Nat) := k%256=187 ∨ k%256=206

def Selects : Nat → Prop :=
fun p => allN (fun k => allN (fun l => allN (fun q => allN (fun r =>
  implies (agrees p k l) (implies (leN 8 q) (implies (leN 8 r)
   (implies (eqN (payment k q) 2) (implies (eqN (payment l r) 2) (eqN q r)))))))))

def Decides : Nat → Prop :=
fun p => allN (fun k => allN (fun l => implies (agrees p k l)
  (allN (fun q => implies (leN 8 q) (eqN (payment k q) (payment l q))))))

def ReadsOne : Nat → Prop :=
fun p => allN (fun k => allN (fun l => implies (agrees p k l)
  (eqN (payment k 8) (payment l 8))))

def Compares : Nat → Prop :=
fun p => allN (fun k => allN (fun l => allN (fun u => allN (fun v =>
   implies (reflects k l) (implies (reflects u v) (implies (agrees p k u)
     (iffP (neN (payment k 8) (payment l 8)) (neN (payment u 8) (payment v 8)))))))))

def ScheduleLaw : Prop :=
allN (fun k => allN (fun q => implies (leN 8 q)
  (eqN (payment k q) (prediction k q))))

def UniqueLaw : Prop :=
allN (fun k => allN (fun q => allN (fun r => implies (leN 8 q) (implies (leN 8 r)
  (implies (eqN (payment k q) 2) (implies (eqN (payment k r) 2) (eqN q r)))))))

def MirrorLaw : Prop :=
allN (fun k => allN (fun l => implies (reflects k l)
  (iffP (neN (payment k 8) (payment l 8)) (cut k))))

def SelectLaw : Prop :=
allN (fun p => iffP (Selects p) (leN 18 p))

def DecideLaw : Prop :=
allN (fun p => iffP (Decides p) (leN 76 p))

def PriceLaw : Prop :=
allN (fun p => both (iffP (ReadsOne p) (leN 9 p)) (iffP (Compares p) (leN 8 p)))

private def roster (k q : Nat) : Prop :=
  q=8 ∧ (k%512=187 ∨ k%512=206 ∨ k%512=315 ∨ k%512=334) ∨
  q=9 ∧ (k%2048=1102 ∨ k%2048=1614 ∨ k%1024=571) ∨
  q=10 ∧ (k%8192=78 ∨ k%8192=6222) ∨
  q=11 ∧ (k%32768=10318 ∨ k%32768=18510) ∨
  q=12 ∧ (k%131072=26702 ∨ k%131072=59470) ∨
  q=13 ∧ k%262144=125006 ∨
  lateTest k q

private theorem register (k q : Nat) (lo : 8≤q) :
    (if q<14 then earlyTest k q else lateTest k q) ↔ roster k q := by
  by_cases h : q<14
  · rw [ite_eq_left h]
    interval_cases q <;> simp [roster,earlyTest,lateTest]
  · rw [ite_eq_right h]
    simp [roster,show q≠8 by omega, show q≠9 by omega, show q≠10 by omega, show q≠11 by omega, show q≠12 by omega, show q≠13 by omega]

private abbrev Cell := Nat × Nat × Nat
private def keys : List Cell :=
  [(8,9,187),
   (8,9,206),
   (8,9,315),
   (8,9,334),
   (9,11,1102),
   (9,11,1614),
   (9,10,571),
   (10,13,78),
   (10,13,6222),
   (11,15,10318),
   (11,15,18510),
   (12,17,26702),
   (12,17,59470),
   (13,18,125006),
   (70,18,256078),
   (72,18,6203)]

private def apart (a b : Cell) :=
  decide (a.1=b.1 ∨ a.2.2 % 2^(min a.2.1 b.2.1) ≠ b.2.2 % 2^(min a.2.1 b.2.1))

private theorem compatible : keys.all (fun a => keys.all (apart a)) = true := by decide +kernel

private theorem trim {k i j v : Nat} (h : k % 2^i = v) (lo : j ≤ i) :
    k%2^j = v%2^j := by
  rw [←h,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 lo)]

private theorem node {k q : Nat} (A : roster k q) :
    ∃ a ∈ keys, a.1=q ∧ a.2.1≤18 ∧ k%2^a.2.1=a.2.2 := by
  unfold roster lateTest at A
  rcases A with ⟨rfl,H|H|H|H⟩ | ⟨rfl,H|H|H⟩ | ⟨rfl,H|H⟩ | ⟨rfl,H|H⟩ | ⟨rfl,H|H⟩ | ⟨rfl,H⟩ | ⟨rfl,H,_⟩ | ⟨rfl,H,_⟩
  · exact ⟨(8,9,187), by decide, rfl, by decide, H⟩
  · exact ⟨(8,9,206), by decide, rfl, by decide, H⟩
  · exact ⟨(8,9,315), by decide, rfl, by decide, H⟩
  · exact ⟨(8,9,334), by decide, rfl, by decide, H⟩
  · exact ⟨(9,11,1102), by decide, rfl, by decide, H⟩
  · exact ⟨(9,11,1614), by decide, rfl, by decide, H⟩
  · exact ⟨(9,10,571), by decide, rfl, by decide, H⟩
  · exact ⟨(10,13,78), by decide, rfl, by decide, H⟩
  · exact ⟨(10,13,6222), by decide, rfl, by decide, H⟩
  · exact ⟨(11,15,10318), by decide, rfl, by decide, H⟩
  · exact ⟨(11,15,18510), by decide, rfl, by decide, H⟩
  · exact ⟨(12,17,26702), by decide, rfl, by decide, H⟩
  · exact ⟨(12,17,59470), by decide, rfl, by decide, H⟩
  · exact ⟨(13,18,125006), by decide, rfl, by decide, H⟩
  · exact ⟨(70,18,256078), by decide, rfl, by decide, trim H (by decide : 18 ≤ 74)⟩
  · exact ⟨(72,18,6203), by decide, rfl, by decide, trim H (by decide : 18 ≤ 72)⟩

private theorem same_cell {k l q r : Nat} (A : roster k q) (B : roster l r)
    (E : k%2^18=l%2^18) : q=r := by
  obtain ⟨a,M,ha,da,X⟩ := node A
  obtain ⟨b,N,hb,db,Y⟩ := node B
  have T := List.all_eq_true.mp (List.all_eq_true.mp compatible a M) b N
  have H : a.1=b.1 ∨ a.2.2%2^(min a.2.1 b.2.1)≠b.2.2%2^(min a.2.1 b.2.1) :=
    of_decide_eq_true T
  rcases H with H|H
  · exact ha.symm.trans (H.trans hb)
  · exfalso
    apply H
    have J : min a.2.1 b.2.1 ≤ 18 := le_trans (min_le_left _ _) da
    rw [← trim X (min_le_left _ _),← trim Y (min_le_right _ _),trim E J,
        Nat.mod_mod_of_dvd _ (pow_dvd_pow _ J)]

private theorem nest {p d k l : Nat} (E : agrees p k l) (L : d≤p) :
    agrees d k l := by
  unfold agrees
  exact (trim E L).trans (Nat.mod_mod_of_dvd _ (pow_dvd_pow _ L))

private theorem stable {k l p : Nat} (A : agrees p k l) (L : 76 ≤ p) (q : Nat) :
    roster k q ↔ roster l q := by
  have h9 : k%512=l%512 := nest A (by omega : 9≤p)
  have h10 : k%1024=l%1024 := nest A (by omega : 10≤p)
  have h11 : k%2048=l%2048 := nest A (by omega : 11≤p)
  have h13 : k%8192=l%8192 := nest A (by omega : 13≤p)
  have h15 : k%32768=l%32768 := nest A (by omega : 15≤p)
  have h17 : k%131072=l%131072 := nest A (by omega : 17≤p)
  have h18 : k%262144=l%262144 := nest A (by omega : 18≤p)
  have h72 : k%4722366482869645213696=l%4722366482869645213696 := nest A (by omega : 72≤p)
  have h74 : k%18889465931478580854784=l%18889465931478580854784 := nest A (by omega : 74≤p)
  have h76 : k%75557863725914323419136=l%75557863725914323419136 := nest A (by omega : 76≤p)
  unfold roster lateTest
  norm_num only [Nat.reducePow]
  rw [h9,h10,h11,h13,h15,h17,h18,h72,h74,h76]

theorem schedule_law : ScheduleLaw := by
  intro k q low
  have h : 138 < 2^q :=
    lt_of_lt_of_le (by decide : 138 < 2^8) (Nat.pow_le_pow_right (by decide) low)
  exact Stripes.Reentry.every_depth k h

private theorem exact_read (k q : Nat) (low : 8≤q) :
    payment k q = if roster k q then 2 else 0 := by
  rw [show payment k q=prediction k q from schedule_law k q low,prediction]
  exact if_congr (register k q low) rfl rfl

private theorem recorded {k q : Nat} (low : 8≤q) (H : payment k q=2) : roster k q := by
  rw [exact_read _ _ low] at H
  split at H
  · assumption
  · contradiction

theorem unique_law : UniqueLaw := by
  intro k q r h i X Y
  exact same_cell (recorded h X) (recorded i Y) rfl

theorem mirror_law : MirrorLaw := by
  intro k l h
  exact Stripes.Continue.break138 h

theorem select_law : SelectLaw := by
  intro p
  constructor
  · intro D
    change 18 ≤ p
    by_contra! h
    have E : agrees p 125006 26589047229808068520014 :=
      nest (by unfold agrees; decide +kernel : agrees 17 _ _) (by omega)
    have U := D _ _ 13 70 E (by unfold leN;decide) (by unfold leN;decide)
    have J : payment 125006 13=2 := by
      rw [exact_read _ _ (by decide)]
      apply ite_eq_left
      unfold roster lateTest evenX oddX
      decide +kernel
    have K : payment 26589047229808068520014 70=2 := by
      rw [exact_read _ _ (by decide)]
      apply ite_eq_left
      unfold roster lateTest evenX oddX
      decide +kernel
    exact (by decide : (13:Nat) ≠ 70) (U J K)
  · intro L k l q r E M N X Y
    exact same_cell (recorded M X) (recorded N Y) (nest E L)

theorem decide_law : DecideLaw := by
  intro p
  constructor
  · intro D
    change 76 ≤ p
    by_contra! h
    have E : agrees p 7699581298329487665230 45478513161286649374798 :=
      nest (by unfold agrees;decide +kernel : agrees 75 _ _) (by omega)
    have U := D _ _ E 70 (by unfold leN;decide)
    unfold eqN at U
    rw [exact_read _ _ (by decide),exact_read _ _ (by decide)] at U
    norm_num [roster,lateTest,evenX,oddX] at U
  · intro L k l E q low
    unfold eqN
    rw [exact_read _ _ low,exact_read _ _ low]
    exact if_congr (stable E L q) rfl rfl

theorem price_law : PriceLaw := by
  intro p
  constructor
  · constructor
    · intro H
      change 9≤p
      by_contra! h
      have E : agrees p 187 443 :=
        nest (by unfold agrees;decide : agrees 8 _ _) (by omega)
      have U := H _ _ E
      unfold eqN payment at U
      rw [Stripes.Continue.at138, Stripes.Continue.at138] at U
      norm_num at U
    · intro L k l E
      have T : k%512=l%512 := nest E L
      unfold eqN payment
      rw [Stripes.Continue.at138, Stripes.Continue.at138,T]
  · constructor
    · intro H
      change 8≤p
      by_contra! h
      have E : agrees p 59 187 :=
        nest (by unfold agrees;decide : agrees 7 _ _) (by omega)
      have A : reflects 59 78 := by unfold reflects;decide
      have B : reflects 187 462 := by unfold reflects;decide
      have F : cut 59 ↔ cut 187 :=
        (mirror_law _ _ A).symm.trans ((H _ _ _ _ A B E).trans (mirror_law _ _ B))
      revert F
      unfold cut
      decide
    · intro L k l u v A B E
      have T : k%256=u%256 := nest E L
      have Q : cut k ↔ cut u := by unfold cut;rw [T]
      exact (mirror_law k l A).trans (Q.trans (mirror_law u v B).symm)

end OneDepth
