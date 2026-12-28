import Totals

/- Which eight-bit endings really occur at the necessary zero count?
   A seed need only be lifted two rounds to read its ending. Lifting to
   five rounds supplies a genuine witness, whether or not it is a hit. -/
namespace Endings
open Window.Rung Window.Slots Window.Samples Window.Census Window.K Window.Warning

def labels (k B : ℕ) := (seeds k B).map fun s => (lift k s 2).r % 256

def candidates (k a : ℕ) := ∃ x : ℕ, 2^(2*k) ∣ ways x k ∧ x%256=a

theorem extract {k B : ℕ} (hk : 4≤k) (enough : B+6 ≤ 2*k)
    (table : Table k B (seeds k B).toFinset)
    {x : ℕ} {s : Seed} (h : s ∈ (seeds k B).toFinset) (fit : Fits k s x)
    (test : 2^(2*k) ∣ ways x k) : x%256 = (lift k s 2).r%256 := by
  obtain ⟨live,small⟩ := table.good _ h
  have p : precision 2 = 6 := rfl
  have deep := dvd_trans (Nat.pow_dvd_pow 2 (by omega : s.v+precision 2 ≤ 2*k)) test
  have same := (reconstruct live (by omega) fit 2).mp deep
  have dv : 256 ∣ step k (lift k s 2) := by
    rw [step_eq,step,stride,←pow_add]
    have enough' : 2 ≤ k.log2 := by
      apply (Nat.le_log2 (by omega)).mpr
      change 4 ≤ k
      omega
    exact Nat.pow_dvd_pow 2 (by omega : 8 ≤ k.log2+s.a+precision 2)
  exact (Nat.mod_mod_of_dvd x dv).symm.trans (congrArg (·%256) same)

theorem exact_list {k B : ℕ} (hk : 4≤k) (enough : B+6 ≤ 2*k) (top : 2*k≤62)
    (table : Table k B (seeds k B).toFinset) (a : ℕ) :
    candidates k a ↔ a ∈ labels k B := by
  have pos : 0 < k := by omega
  unfold labels
  rw [List.mem_map]
  constructor
  · rintro ⟨x,test,rfl⟩
    obtain ⟨s,h,fit⟩ := table.cover x (dvd_trans (Nat.pow_dvd_pow 2 (by omega : B ≤ 2*k)) test)
    exact ⟨s,List.mem_toFinset.mp h,(extract hk enough table h fit test).symm⟩
  · rintro ⟨s,h,rfl⟩
    have mem := List.mem_toFinset.mpr h
    have live := (table.good _ mem).1
    have total := (live.all pos 5).zero
    have eq := (advance k s 5).2
    have p : precision 5 = 62 := rfl
    have test := dvd_trans (Nat.pow_dvd_pow 2 (by omega : 2*k ≤ (lift k s 5).v)) total
    exact ⟨_,test,extract hk enough table mem (nested k s 5) test⟩

def keys18 : List ℕ := [16,17,18,131,4,37,165,6,7,8,9,10,154,11,12,13,14,15]
def keys20 : List ℕ := [16,17,18,146,99,19,196,20,5,6,7,8,9,41,10,11,12,13,14,15]

set_option maxHeartbeats 1300000 in
theorem rows18 : labels 18 12 = keys18 := by
  unfold labels
  rw [points]
  decide +kernel

set_option maxHeartbeats 1300000 in
theorem rows20 : labels 20 10 = keys20 := by decide +kernel

theorem exact18 (a : ℕ) : candidates 18 a ↔ a ∈ keys18 :=
  rows18 ▸ exact_list (by decide) (by decide) (by decide) table18 a

theorem exact20 (a : ℕ) : candidates 20 a ↔ a ∈ keys20 :=
  rows20 ▸ exact_list (by decide) (by decide) (by decide) table20 a

end Endings
