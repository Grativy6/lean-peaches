import ArrowCode
import Mathlib.Tactic.IntervalCases

namespace Marked
open Twelve

theorem balances {A B : Space} (F : Frame A B) {m n : ℕ}
    (h : chosen A B m = chosen A B n) :
    code (fun i => bit m i - bit n i) = just (diag z) := by
  rw [←selection,←selection,from_arrows,from_arrows] at h
  let D := code (fun i => bit m i - bit n i)
  have split : sum D (code (bit n)) = code (bit m) := by
    simp only [D,code,sum,add,plus,Prod.mk.injEq]
    refine ⟨⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,?_,?_⟩,?_,?_⟩ <;> ring
  rw [←split,actual_sum] at h
  have D0 := add_right_cancel (h.trans (zero_add _).symm)
  have V : openMark A B D = 0 := (smul_eq_zero.mp D0).resolve_left (by norm_num)
  unfold openMark at V
  rw [add_assoc] at V
  obtain ⟨a,b,c⟩ := rigid F (t:=D.1) ⟨rfl,rfl⟩ V
  exact Prod.ext a (Prod.ext b c)

def aliases (m n : ℕ) : Prop :=
  m=n ∨ (m<64 ∧ n=m+4032) ∨ (n<64 ∧ m=n+4032) ∨
  (m=1349 ∧ n=2746) ∨ (m=2746 ∧ n=1349)

theorem compact (g : ℕ → ℤ) (h : code g = just (diag z))
    (bounds : ∀ i, -1 ≤ g i ∧ g i ≤ 1) :
    g 1 = -g 0 ∧ g 2 = g 0 ∧ g 3 = -g 0 ∧ g 4 = -g 0 ∧ g 5 = -g 0 ∧
    g 7 = g 6-2*g 0 ∧ g 8 = g 6 ∧ g 9 = g 7 ∧ g 10 = g 6 ∧ g 11 = g 7 := by
  simp only [code,just,diag,z,Prod.mk.injEq] at h
  have a := bounds 6
  have b := bounds 8
  have c := bounds 10
  obtain ⟨⟨⟨x,x',r⟩,⟨y,y',_⟩,z0,z',_⟩,i,j⟩ := h
  have key : g 10 = 3*g 6-2*g 8 := by linarith only [x',y',z',r,i,j,z0]
  have eq : g 8 = g 6 := by
    clear x x' y y' z0 z' r i j
    omega
  refine ⟨?_,?_,?_,?_,?_,?_,eq,?_,?_,?_⟩ <;> linarith only [x,x',y,y',z0,z',r,i,j,eq]

theorem difference (g f : ℕ → ℤ) (k : ℕ) :
    number (fun i => g i - f i) k = number g k - number f k := by
  induction k with
  | zero => simp [number]
  | succ j ih => rw [number,number,number,ih]; ring

theorem small (m i : ℕ) : 0 ≤ bit m i ∧ bit m i ≤ 1 := by
  unfold bit; split <;> decide

theorem total (m n : ℕ)
    (h : ∀ i, i < 12 → bit m i - bit n i = 1 ∨ bit m i - bit n i = -1) :
    number (bit m) 12 + number (bit n) 12 = 4095 := by
  have H : ∀ k, k ≤ 12 → number (bit m) k + number (bit n) k = 2^k-1 := by
    intro k
    induction k with
    | zero => simp [number]
    | succ j ih =>
      intro hj
      have E : bit m j + bit n j = 1 := by
        have := h j hj
        have := small m j
        have := small n j
        omega
      rw [number,number,pow_succ]
      linear_combination ih (by omega) + (2:ℤ)^j * E
  exact H 12 (by decide)

theorem ends {x y : ℤ} (a : -1 ≤ y ∧ y ≤ 1) (b : -1 ≤ y-2*x ∧ y-2*x ≤ 1) :
    (y=1 ∧ x=1) ∨ (y= -1 ∧ x= -1) ∨ x=0 := by omega

theorem outer {m n : ℕ} {y : ℤ} (hm : m<4096) (hn : n<4096)
    (a : -1 ≤ y ∧ y ≤ 1) (e : (m:ℤ)-n=4032*y) : aliases m n := by
  have L : y=0 ∨ y=1 ∨ y= -1 := by omega
  rcases L with rfl|rfl|rfl
  · left;omega
  · right;right;left;omega
  · right;left;omega

theorem middle {m n : ℕ} {x y : ℤ} (T : (m:ℤ)+n=4095)
    (L : (y=1 ∧ x=1) ∨ (y= -1 ∧ x= -1) ∨ x=0)
    (K : x ≠ 0) (E : (m:ℤ)-n=4032*y-5429*x) : aliases m n := by
  rcases L with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|H
  · right;right;right;left;omega
  · right;right;right;right;omega
  · contradiction

set_option maxHeartbeats 2200000
theorem classified {m n : ℕ} (hm : m<4096) (hn : n<4096)
    (h : code (fun i => bit m i - bit n i) = just (diag z)) : aliases m n := by
  let g := fun i => bit m i - bit n i
  have bounds : ∀ i, -1 ≤ g i ∧ g i ≤ 1 := by
    intro i
    have := small m i
    have := small n i
    unfold g; omega
  obtain ⟨e1,e2,e3,e4,e5,e7,e8,e9,e10,e11⟩ := compact g h bounds
  clear h
  have M : number (bit m) 12 = m := by rw [recover,Nat.mod_eq_of_lt (show m < 2^12 from hm)]
  have N : number (bit n) 12 = n := by rw [recover,Nat.mod_eq_of_lt (show n < 2^12 from hn)]
  have D : number g 12 = ↑m - ↑n := by rw [difference,M,N]
  have E : (m:ℤ)-n = 4032*g 6 - 5429*g 0 := by
    rw [←D]
    simp only [number,e1,e2,e3,e4,e5,e7,e8,e9,e10,e11]
    ring
  have a := bounds 6
  have b := bounds 7
  have L : (g 6 = 1 ∧ g 0 = 1) ∨ (g 6 = -1 ∧ g 0 = -1) ∨ g 0 = 0 := by
    rw [e7] at b
    exact ends a b
  clear D
  by_cases K : g 0=0
  · apply outer hm hn a
    simpa [K] using E
  have W : ∀ i, i < 12 → g i = 1 ∨ g i = -1 := by
    intro i hi
    rcases L with ⟨P,Q⟩|⟨P,Q⟩|Q
    · interval_cases i <;> norm_num [e1,e2,e3,e4,e5,e7,e8,e9,e10,e11,P,Q]
    · interval_cases i <;> norm_num [e1,e2,e3,e4,e5,e7,e8,e9,e10,e11,P,Q]
    · contradiction
  have T := total m n W
  rw [M,N] at T
  exact middle T L K E

end Marked

namespace Marked
open Twelve

def covers (n m : ℕ) := ∀ i : ℕ, i < 12 → m.testBit i = true → n.testBit i = true

set_option maxHeartbeats 5000000
theorem supplement (m : ℕ) (hm : m<64) :
    selected (m+4032)=selected m ∧ covers (m+4032) m := by
  let ok := fun a : ℕ => (selected (a+4032) == selected a) &&
    (List.range 12).all (fun i => !a.testBit i || (a+4032).testBit i)
  have test : (List.range 64).all ok = true := by decide +kernel
  have h := List.all_eq_true.mp test m (List.mem_range.mpr hm)
  simp only [ok,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at h
  refine ⟨h.1,?_⟩
  intro i hi H
  simpa [H] using h.2 i hi

theorem center_pair :
    selected 1349=just center ∧ selected 2746=just center := by decide +kernel

theorem coincide {A B : Space} (F : Frame A B) {m n : ℕ} (hm : m<4096) (hn : n<4096) :
    chosen A B m = chosen A B n ↔ aliases m n := by
  refine ⟨fun h => classified hm hn (balances F h),?_⟩
  rw [←selection,←selection]
  rintro (rfl|⟨u,rfl⟩|⟨u,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · rfl
  · rw [(supplement m u).1]
  · rw [(supplement n u).1]
  · rw [center_pair.1,center_pair.2]
  · rw [center_pair.1,center_pair.2]

theorem listed {m : ℕ} (h : m ∈ Twelve.all) :
    0<m ∧ m<4032 ∧ m≠1349 ∧ m≠2746 := by
  have X : Twelve.all.all (fun i => 0 < i && i < 4032 && i != 1349 && i != 2746) = true :=
    by decide +kernel
  simpa [and_assoc] using List.all_eq_true.mp X m h

theorem least {A B : Space} (F : Frame A B) {m n : ℕ}
    (hm : m ∈ Twelve.all) (hn : n<4096) (e : chosen A B m=chosen A B n) :
    covers n m := by
  obtain ⟨_,a,b,c⟩ := listed hm
  rcases (coincide F (by omega) hn).mp e with rfl|⟨z,rfl⟩|⟨_,_⟩|⟨_,_⟩|⟨_,_⟩
  · exact fun _ _ x => x
  · exact (supplement _ z).2
  all_goals omega

def intact (lost : List ℕ) (m : ℕ) : Prop :=
  ∀ i ∈ lost, i < 12 → m.testBit i = false
def available (A B : Space) (lost : List ℕ) (m : ℕ) : Prop :=
  ∃ n, 0<n ∧ n<4096 ∧ intact lost n ∧ chosen A B m=chosen A B n

theorem survives {A B : Space} (F : Frame A B) (lost : List ℕ) {m : ℕ}
    (hm : m ∈ Twelve.all) : available A B lost m ↔ intact lost m := by
  obtain ⟨a,b,_⟩ := listed hm
  refine ⟨?_, fun k => ⟨m,a,by omega,k,rfl⟩⟩
  rintro ⟨n,_,hn,k,e⟩ i hi u
  have X := least F hm hn e i u
  rw [k i hi u] at X
  cases h : m.testBit i
  · rfl
  · exact (X h).symm

end Marked
