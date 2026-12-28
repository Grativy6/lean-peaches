import Meters19
noncomputable section
namespace Window.Exponents

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2000000

def gate2357 : Meter := ⟨2357,2356,0x3dfbfca93eacc39f277bd8ee6febdf3d288e57bcdfdbdcd5fafa36c6dd6d5fe741f1fbc0bad75cf6f71fd88dd1b8fd86ced541ccb7bca0ab5456ff2b1e67f7b26af5f7d47cedf9dcffc87b97e92d237d2efc6e83c95e7efbf7e6faff9fdb552c1be3b2dbb36e3d362bfb7c9fc7f41dd6f8b5edb8fa5dcf35bef517f725bcbdb11b3fafed799293c6a7bfd477bba656fdd9fa5f7defdfd9c1b5dfedae730f23279ecffbb5f3debffeb9bef6d6f7a171ddbe56f20e9bb29e5ed1ebb4df72ac6b7fcdd665fc86c37b473f7d92013761eef95aeac76cfacc3b2a9f9eb34e98f9aa3cae6af3c68cc6cdbfcfb7e75fa7fef6a6fef3cf5bf9b87fd7faf396a9b74347f98f777dafffb7b4d6fb5bf7bdffe0fc7bbd69f8ea265e7bfdbba1f7a7e0fd4ef65322fa70dffff⟩
def support2357 : ℕ := 0x13aefb6d6b4c5dcae7dacc9bbbe2370c5f0f1fb467af1266efc9d91e6edebff7bb37938ba72afd97e9b93f839f73e6fb1679ceecfa977a2e6f2bce5ffbe1777b87ae5e2bb7dff74395781deda6ef5c57bdfdf79530ddf5b66b50de5bb7d57f5effcff1e36e25becee6c67fed7fc69fd925a738d5b30abf94a3fbd3c8cf7146df8cd2f5e7bb731df7bbffbca3ffd0f6d7d4f5ed37ff75d7d9cd6b773e2cfb35d3367e1c7ca0dd6bf77526cce6d7edefefe9ef7265edfc6370bbf697aa7bdd60ce7f81f89b79d0f7feaebb9ef616effbe181dbef75ee6be3f8fd70e9cf67238fbd3c49ff7bce79b55ebfaff3aca69810dd037d9df7a6d9f17d9fbb787ffaefee3175ef88effa9ad5717b667e276d515371bf8fb7dfd17b8bdfbcef433cdf3f6bad2b5fe3fb7f779f

theorem row2357_0 : rowOK 16 2357 support2357 0 1024=true := by decide +kernel
theorem row2357_1024 : rowOK 16 2357 support2357 1024 1024=true := by decide +kernel
theorem row2357_2048 : rowOK 16 2357 support2357 2048 309=true := by decide +kernel
theorem column2357_0 : columnOK 2357 support2357 gate2357.mask 0 1024=true := by decide +kernel
theorem column2357_1024 : columnOK 2357 support2357 gate2357.mask 1024 1024=true := by decide +kernel
theorem column2357_2048 : columnOK 2357 support2357 gate2357.mask 2048 308=true := by decide +kernel

theorem safe2357 : Honest 16 gate2357 := by
  refine make (q:=2357) (d:=2356) (image:=support2357) (mask:=gate2357.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    by_cases cut0 : i < 1024
    · exact row_part row2357_0 (by omega) cut0
    by_cases cut1024 : i < 2048
    · exact row_part row2357_1024 (by omega) cut1024
    exact row_part row2357_2048 (by omega) hi
  · intro i hi
    by_cases cut0 : i < 1024
    · exact column_part column2357_0 (by omega) cut0
    by_cases cut1024 : i < 2048
    · exact column_part column2357_1024 (by omega) cut1024
    exact column_part column2357_2048 (by omega) hi

def gate2791 : Meter := ⟨2791,465,0x16f5bbf05dfdb8e1e6cfa32fead9f3b7febdea8dcbf9f372beb75fc9ff836d0cbb2e492c9be5bf5f3d3bf1c8ddbeae4bf6af7c693fff75753ffff⟩
def support2791 : ℕ := 0x18f719df5b1d7fbf6efa7bde6d735bddfedbc4d73fc9eefba4bb87fc7ecc798d2413b5cbe7d75b6d6f4bfdef0e676127e654d7ad41f1f791aeedee4fd15e55295edbd92cbfd83d6e3f85dda25cd3cdfadf727fbece9e9d067f731abe3f5cdf94be2be5c9a2e9e5e171e15fc8e77bcd2231ef89b8db93d9aef5ffbd1375332f6eefebd7bf84425ddef09d96b954f90db37877cbd7b5e7f6bb3d3bf7c69f8efb3ad092fe5e7f9dfd2fafe53a9b3de1d6bdf3775f4977fb3976776b7ffff7fc36e729dfdcf217ff675bef07ffbefcafefd7abd957b25ca02fb3af8fabb6d174cfbf8eeda4ffd5ebe943baedf0b8ddf66b891347a8f675fffbaf7dd588b47fef3699dcaf7ff9fef8fea3c907f93b7a526bf27d37f4cfedeafb9df73f5f2ffdfc63e9687bed5ffebe3b1efd9e6c7f73bedafa9f29fd6550967276892bd7b7c3be1dd13ae97288fde55fc75b3eb6c7677b74379be5df9e7deeb1955da9736f77

theorem row2791_0 : rowOK 16 2791 support2791 0 1024=true := by decide +kernel
theorem row2791_1024 : rowOK 16 2791 support2791 1024 1024=true := by decide +kernel
theorem row2791_2048 : rowOK 16 2791 support2791 2048 743=true := by decide +kernel
theorem column2791_0 : columnOK 2791 support2791 gate2791.mask 0 465=true := by decide +kernel

theorem safe2791 : Honest 16 gate2791 := by
  refine make (q:=2791) (d:=465) (image:=support2791) (mask:=gate2791.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    by_cases cut0 : i < 1024
    · exact row_part row2791_0 (by omega) cut0
    by_cases cut1024 : i < 2048
    · exact row_part row2791_1024 (by omega) cut1024
    exact row_part row2791_2048 (by omega) hi
  · intro i hi
    exact column_part column2791_0 (by omega) hi

def set8 : List Meter := [gate311,gate373,gate1303,gate1117,gate1489,gate1861,gate2729,gate3907,gate2357,gate2791]

theorem safeSet8 : Safe 16 set8 :=
  (safe_push safe311 (safe_push safe373 (safe_push safe1303 (safe_push safe1117 (safe_push safe1489 (safe_push safe1861 (safe_push safe2729 (safe_push safe3907 (safe_push safe2357 (safe_push safe2791 (nil_safe _)))))))))))


end Window.Exponents
