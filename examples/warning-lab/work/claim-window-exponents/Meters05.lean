import Meters04
noncomputable section
namespace Window.Exponents

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2000000

def gate193 : Meter := ⟨193,96,0xe9bfa7cffd832c3d5373ffff⟩
def support193 : ℕ := 0x189459f2c9befeb6de9c3bfe278ffc9478c80ff8dff65efff

theorem row193_0 : rowOK 16 193 support193 0 193=true := by decide +kernel
theorem column193_0 : columnOK 193 support193 gate193.mask 0 96=true := by decide +kernel

theorem safe193 : Honest 16 gate193 := by
  refine make (q:=193) (d:=96) (image:=support193) (mask:=gate193.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row193_0 (by omega) hi
  · intro i hi
    exact column_part column193_0 (by omega) hi

def gate449 : Meter := ⟨449,224,0x7fdd7e63d6555efa6be9e3b8806a6dabd3ffdf5b89b7d2db55fdffff⟩
def support449 : ℕ := 0xcff9d7b69fb003fbf3dfbffbe9f7feb4f37f9b3bb7833d771af4b38cbd8aebddbb47edbb69334adffa5dee426587ba579ff794c58b33eff7

theorem row449_0 : rowOK 16 449 support449 0 449=true := by decide +kernel
theorem column449_0 : columnOK 449 support449 gate449.mask 0 224=true := by decide +kernel

theorem safe449 : Honest 16 gate449 := by
  refine make (q:=449) (d:=224) (image:=support449) (mask:=gate449.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row449_0 (by omega) hi
  · intro i hi
    exact column_part column449_0 (by omega) hi

def gate1153 : Meter := ⟨1153,288,0xd3cff97ff57b75bffb7b8fb8a36cfc143e3117fb9e1d5d9185f747ad5dbf53c3f11bffff⟩
def support1153 : ℕ := 0x1119f661f9eaf6d9cfe1ae7ff9cc1aff97dfce31ebe97594c9538f7e6e5476eb1fee9df9f266d27ffee2ec4587f73cd6fe5def756fb6fd96d3981a7db1baeeefe7f7f8bfbc69fcdeedbfaf7aee3ce7ef73fafdbd6c567b8fa70dcf7d4c8d7ddf538fb4bbd9ae4a72791af77a657375dffde3cff66f34883a7e1ef3edec0f2fbe77b43233a654fe5937bfe9eed30effbbf

theorem row1153_0 : rowOK 16 1153 support1153 0 1024=true := by decide +kernel
theorem row1153_1024 : rowOK 16 1153 support1153 1024 129=true := by decide +kernel
theorem column1153_0 : columnOK 1153 support1153 gate1153.mask 0 288=true := by decide +kernel

theorem safe1153 : Honest 16 gate1153 := by
  refine make (q:=1153) (d:=288) (image:=support1153) (mask:=gate1153.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    by_cases cut0 : i < 1024
    · exact row_part row1153_0 (by omega) cut0
    exact row_part row1153_1024 (by omega) hi
  · intro i hi
    exact column_part column1153_0 (by omega) hi

def set1 : List Meter := [gate193,gate449,gate1153]

theorem safeSet1 : Safe 16 set1 :=
  (safe_push safe193 (safe_push safe449 (safe_push safe1153 (nil_safe _))))


end Window.Exponents
