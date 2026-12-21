import OneBit

noncomputable section
namespace FirstBits
open Ledger Rhythm OneBit Carry

def slow : ℝ := bank hi
def fast : ℝ := bank lo

theorem full_window {q : ℝ} (a : lo ≤ q) (b : q ≤ hi) :
    slow ≤ bank q ∧ bank q ≤ fast := bank_range a b

theorem ordered : slow ≤ fast := by norm_num [slow,fast,bank,hi,lo]

theorem first_01 : First slow fast 1 8327 := by
  apply certificate (a:=930973) (b:=6794) (c:=210065) (d:=1533) ordered
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · norm_num [slow,bank,hi]
  · norm_num [fast,bank,lo]
  · rw [scaled 1 (by decide),scaled 1 (by decide)]
    norm_num [slow,fast,total,bank,hi,lo]

theorem first_02 : First slow fast 2 4930 := by
  apply certificate (a:=930973) (b:=3397) (c:=420130) (d:=1533) ordered
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · norm_num [slow,bank,hi]
  · norm_num [fast,bank,lo]
  · rw [scaled 2 (by decide),scaled 2 (by decide)]
    norm_num [slow,fast,total,bank,hi,lo]

theorem first_03 : First slow fast 3 2465 := by
  apply certificate (a:=510843) (b:=932) (c:=840260) (d:=1533) ordered
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · norm_num [slow,bank,hi]
  · norm_num [fast,bank,lo]
  · rw [scaled 3 (by decide),scaled 3 (by decide)]
    norm_num [slow,fast,total,bank,hi,lo]

theorem first_04 : First slow fast 4 2465 := by
  apply certificate (a:=510843) (b:=466) (c:=2191363) (d:=1999) ordered
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · norm_num [slow,bank,hi]
  · norm_num [fast,bank,lo]
  · rw [scaled 4 (by decide),scaled 4 (by decide)]
    norm_num [slow,fast,total,bank,hi,lo]

theorem first_05 : First slow fast 5 2232 := by
  apply certificate (a:=510843) (b:=233) (c:=4382726) (d:=1999) ordered
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · norm_num [slow,bank,hi]
  · norm_num [fast,bank,lo]
  · rw [scaled 5 (by decide),scaled 5 (by decide)]
    norm_num [slow,fast,total,bank,hi,lo]

theorem first_06 : First slow fast 6 1116 := by
  apply certificate (a:=1021686) (b:=233) (c:=3871883) (d:=883) ordered
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · norm_num [slow,bank,hi]
  · norm_num [fast,bank,lo]
  · rw [scaled 6 (by decide),scaled 6 (by decide)]
    norm_num [slow,fast,total,bank,hi,lo]

theorem first_07 : First slow fast 7 558 := by
  apply certificate (a:=2043372) (b:=233) (c:=2850197) (d:=325) ordered
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · norm_num [slow,bank,hi]
  · norm_num [fast,bank,lo]
  · rw [scaled 7 (by decide),scaled 7 (by decide)]
    norm_num [slow,fast,total,bank,hi,lo]

theorem first_08 : First slow fast 8 279 := by
  apply certificate (a:=4086744) (b:=233) (c:=806825) (d:=46) ordered
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · norm_num [slow,bank,hi]
  · norm_num [fast,bank,lo]
  · rw [scaled 8 (by decide),scaled 8 (by decide)]
    norm_num [slow,fast,total,bank,hi,lo]

theorem first_09 : First slow fast 9 279 := by
  apply certificate (a:=8980313) (b:=256) (c:=806825) (d:=23) ordered
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · norm_num [slow,bank,hi]
  · norm_num [fast,bank,lo]
  · rw [scaled 9 (by decide),scaled 9 (by decide)]
    norm_num [slow,fast,total,bank,hi,lo]

theorem first_10 : First slow fast 10 279 := by
  apply certificate (a:=8980313) (b:=128) (c:=10593963) (d:=151) ordered
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · norm_num [slow,bank,hi]
  · norm_num [fast,bank,lo]
  · rw [scaled 10 (by decide),scaled 10 (by decide)]
    norm_num [slow,fast,total,bank,hi,lo]

theorem first_11 : First slow fast 11 279 := by
  apply certificate (a:=8980313) (b:=64) (c:=30168239) (d:=215) ordered
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · norm_num [slow,bank,hi]
  · norm_num [fast,bank,lo]
  · rw [scaled 11 (by decide),scaled 11 (by decide)]
    norm_num [slow,fast,total,bank,hi,lo]

theorem first_12 : First slow fast 12 247 := by
  apply certificate (a:=8980313) (b:=32) (c:=60336478) (d:=215) ordered
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · norm_num [slow,bank,hi]
  · norm_num [fast,bank,lo]
  · rw [scaled 12 (by decide),scaled 12 (by decide)]
    norm_num [slow,fast,total,bank,hi,lo]

theorem first_13 : First slow fast 13 247 := by
  apply certificate (a:=8980313) (b:=16) (c:=129653269) (d:=231) ordered
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · norm_num [slow,bank,hi]
  · norm_num [fast,bank,lo]
  · rw [scaled 13 (by decide),scaled 13 (by decide)]
    norm_num [slow,fast,total,bank,hi,lo]

theorem first_14 : First slow fast 14 247 := by
  apply certificate (a:=8980313) (b:=8) (c:=268286851) (d:=239) ordered
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · norm_num [slow,bank,hi]
  · norm_num [fast,bank,lo]
  · rw [scaled 14 (by decide),scaled 14 (by decide)]
    norm_num [slow,fast,total,bank,hi,lo]

theorem first_15 : First slow fast 15 243 := by
  apply certificate (a:=8980313) (b:=4) (c:=536573702) (d:=239) ordered
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · norm_num [slow,bank,hi]
  · norm_num [fast,bank,lo]
  · rw [scaled 15 (by decide),scaled 15 (by decide)]
    norm_num [slow,fast,total,bank,hi,lo]

theorem first_16 : First slow fast 16 241 := by
  apply certificate (a:=8980313) (b:=2) (c:=1073147404) (d:=239) ordered
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · norm_num [slow,bank,hi]
  · norm_num [fast,bank,lo]
  · rw [scaled 16 (by decide),scaled 16 (by decide)]
    norm_num [slow,fast,total,bank,hi,lo]

theorem first_17 : First slow fast 17 241 := by
  apply certificate (a:=8980313) (b:=1) (c:=2155275121) (d:=240) ordered
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · norm_num [slow,bank,hi]
  · norm_num [fast,bank,lo]
  · rw [scaled 17 (by decide),scaled 17 (by decide)]
    norm_num [slow,fast,total,bank,hi,lo]

theorem first_18 : First slow fast 18 121 := by
  apply certificate (a:=17960626) (b:=1) (c:=2155275121) (d:=120) ordered
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · norm_num [slow,bank,hi]
  · norm_num [fast,bank,lo]
  · rw [scaled 18 (by decide),scaled 18 (by decide)]
    norm_num [slow,fast,total,bank,hi,lo]

theorem first_19 : First slow fast 19 61 := by
  apply certificate (a:=35921252) (b:=1) (c:=2155275121) (d:=60) ordered
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · norm_num [slow,bank,hi]
  · norm_num [fast,bank,lo]
  · rw [scaled 19 (by decide),scaled 19 (by decide)]
    norm_num [slow,fast,total,bank,hi,lo]

theorem first_20 : First slow fast 20 31 := by
  apply certificate (a:=71842504) (b:=1) (c:=2155275121) (d:=30) ordered
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · norm_num [slow,bank,hi]
  · norm_num [fast,bank,lo]
  · rw [scaled 20 (by decide),scaled 20 (by decide)]
    norm_num [slow,fast,total,bank,hi,lo]

theorem first_21 : First slow fast 21 16 := by
  apply certificate (a:=143685008) (b:=1) (c:=2155275121) (d:=15) ordered
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · norm_num [slow,bank,hi]
  · norm_num [fast,bank,lo]
  · rw [scaled 21 (by decide),scaled 21 (by decide)]
    norm_num [slow,fast,total,bank,hi,lo]

theorem first_22 : First slow fast 22 8 := by
  apply certificate (a:=287370016) (b:=1) (c:=2011590113) (d:=7) ordered
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · norm_num [slow,bank,hi]
  · norm_num [fast,bank,lo]
  · rw [scaled 22 (by decide),scaled 22 (by decide)]
    norm_num [slow,fast,total,bank,hi,lo]

theorem first_23 : First slow fast 23 4 := by
  apply certificate (a:=574740032) (b:=1) (c:=1724220097) (d:=3) ordered
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · norm_num [slow,bank,hi]
  · norm_num [fast,bank,lo]
  · rw [scaled 23 (by decide),scaled 23 (by decide)]
    norm_num [slow,fast,total,bank,hi,lo]

theorem first_24 : First slow fast 24 2 := by
  apply certificate (a:=1149480064) (b:=1) (c:=1149480065) (d:=1) ordered
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · norm_num [slow,bank,hi]
  · norm_num [fast,bank,lo]
  · rw [scaled 24 (by decide),scaled 24 (by decide)]
    norm_num [slow,fast,total,bank,hi,lo]

theorem first_25 : First slow fast 25 1 := by
  refine ⟨ordered,by decide,by decide,?_,?_⟩
  · intro x y _ _ _ _ n hn
    rw [show n=0 by omega]
    simp [digit,reserve,total]
  · rw [scaled 25 (by decide),scaled 25 (by decide)]
    norm_num [slow,fast,total,bank,hi,lo]

theorem fit_vs_center : First (570519/8327) (bank center) 1 18187 := by
  apply certificate (a:=1141038) (b:=8327) (c:=1351103) (d:=9860)
  · norm_num [bank,center]
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · norm_num
  · norm_num [bank,center]
  · rw [scaled 1 (by decide),scaled 1 (by decide)]
    norm_num [total,bank,center]

end FirstBits
