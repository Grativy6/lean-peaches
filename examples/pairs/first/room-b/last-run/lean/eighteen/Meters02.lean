import Meters01
noncomputable section
namespace Window.Exponents

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2000000

def gate3169 : Meter := ⟨3169,1584,0x2d616dfdb7bef7c5a99d782b5a3df0e5ebb9e7cfc5e36b8559cf6ef3678fc6de7ae92afd57fdeb6c96962e78b8f21eebe52b41adb3fefdf8d2e5efc7eeebfdfffeb3cd2c15bd9f3e7f79d6759ed76240a5af4ffd2d61ab9fcefcd7b2bff76be17eebc0feefec9ffdf793e3588c9c6b6e256d776ec6c31f8dbdf3f65fbedde937f03561233f3f9df7cb9b4dab7fd3ce6f1c6f7f6ad8c736ff8d796f9daaeb24ec75fce87ef5f81f3ec3a74afc5f6bd50d9f35d2fe621bef66bfe57e7e1fc3f17ef2ff73b7ffff⟩
def support3169 : ℕ := 0x15ece9f5b5b6cb5bbfab92bfe7f784df57d4f757fc7eb35577f7b37b3fe3fabf34d657eaa93ecb786dddc9e7bb503541e5b9edbcfaeb7e5d29aceb5721ef84d6fdffbc4426f7b5dce2edeffcff44e583c95f5f66ace3cf3a1711ee3ed1fbf9e39d2de8cecfeacd5bfef3e81b76e5ecffaa97fcfa78f9d3cbbff6857cf2437cedfd03f0f6451bf8f57509c37be5fdef6f0e6578c7ffcac271cfa1d2f5dcc6b67f2b691feaf776491e6246bdf1ee67f5d3083fd6dcb5d9e7cdff7fb9d853acb73edd8eff1dfb69dad3e60d4637bfefb15db9ff1f59cb68ddcfff6fece7c49b6f58f6b8e7b90a8f5f7f72ab3387a1e0fce6eabee2c13be726de33e43efb1ffdffdbb9e6ffdfbfe43f526d39ff65be5ff2d9f374b95f738dbf9dede79f85a7ff6c2daedd7fe34b7eceab8fcbb49b23f7ff79ec5f3dbf589cf17be5e1abaa4ca0ff4955f70a1ff0f2b8e8587c3e5bffbbdf1f3817d3beefa4f4dd6655f26b6f19ef364ab6eafb6eee1d773f56e377f35fe7ddecc25ffd6b1dd7f5815bf8e5ffdaf7fb1e3efd03eefa67631eb943b7

theorem row3169_0 : rowOK 16 3169 support3169 0 1024=true := by decide +kernel
theorem row3169_1024 : rowOK 16 3169 support3169 1024 1024=true := by decide +kernel
theorem row3169_2048 : rowOK 16 3169 support3169 2048 1024=true := by decide +kernel
theorem row3169_3072 : rowOK 16 3169 support3169 3072 97=true := by decide +kernel
theorem column3169_0 : columnOK 3169 support3169 gate3169.mask 0 1024=true := by decide +kernel
theorem column3169_1024 : columnOK 3169 support3169 gate3169.mask 1024 560=true := by decide +kernel

theorem safe3169 : Honest 16 gate3169 := by
  refine make (q:=3169) (d:=1584) (image:=support3169) (mask:=gate3169.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    by_cases cut0 : i < 1024
    · exact row_part row3169_0 (by omega) cut0
    by_cases cut1024 : i < 2048
    · exact row_part row3169_1024 (by omega) cut1024
    by_cases cut2048 : i < 3072
    · exact row_part row3169_2048 (by omega) cut2048
    exact row_part row3169_3072 (by omega) hi
  · intro i hi
    by_cases cut0 : i < 1024
    · exact column_part column3169_0 (by omega) cut0
    exact column_part column3169_1024 (by omega) hi

def gate2003 : Meter := ⟨2003,286,0x227debccfbafafa9bafe3e07feb59242debfed7081dd7f787ca8fbf7ed97afffe0cfffff⟩
def support2003 : ℕ := 0x7ce2e55ef5bf714a81e3137a8efb7de87310d7e8f1d57ed4e56ab9afed3777e69a7c51e55f91b5f6ed5bffbdba66dffcdf76cab06875d772f8a57d2ff8dd7ffe05ab57b32cfed705be74cab6ebfbebf4df1c27f4b9d7c67063bf9de6a75a7fff6dfff8af3f3faf75edf3b5e3772acfdefd0653e6fa6de65be8acb9b6a5fed642edb5aff6e8ecff42f579b8f40b424d986c3da387a6fffd91ffa71b3d36a7afc6776e8989b8e4af71bd3deb39ac9eefb937d750f4a3d777faf6755fa588a6dd772d9bece2bebff83f1ee9a35e78f1477bf47acff672a0fd97ff78bdfed723d78c97ace5fbec31e757d31ffc73677afe6fb1f9da5d9fcbfcd7d73ff

theorem row2003_0 : rowOK 16 2003 support2003 0 1024=true := by decide +kernel
theorem row2003_1024 : rowOK 16 2003 support2003 1024 979=true := by decide +kernel
theorem column2003_0 : columnOK 2003 support2003 gate2003.mask 0 286=true := by decide +kernel

theorem safe2003 : Honest 16 gate2003 := by
  refine make (q:=2003) (d:=286) (image:=support2003) (mask:=gate2003.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    by_cases cut0 : i < 1024
    · exact row_part row2003_0 (by omega) cut0
    exact row_part row2003_1024 (by omega) hi
  · intro i hi
    exact column_part column2003_0 (by omega) hi

def gate2017 : Meter := ⟨2017,336,0xfd6f2d5396f777f6ff7aaf59b773e72d8f24aeef63edf73b34bffad59aa7fb7305d0af1e93ef73d9ffff⟩
def support2017 : ℕ := 0x1dc9910f6d7dc77f722e47b2ffdf34ea97bb58239ebbf34bfd1325f3ee773cba63fe7b6fe3fa8922278eefadc6980af7b176773f87c393e1132ff4b77daf6ef4764ad42e978ee99a16be1fe2ad6023f9755cbbb5039beb6fbb5fe57fc7074fcdb3bbf917cebb91f07fcb8df9f2deac3b5f0698bb7f7df7e862dbfed392fa7efef772f810bdfd8be5faf53ed2aff7aa16db15ff374997b4a3c2d22ff7faffec67d99bd5dfc1bfcfb3df4fefd577afb47e8ff6a5fe7fd4fd77fe91ffc1bf9f1e4c2dab766ffe91dfebdfffcffc766eaf54177725978fbe98cff1d6fe0f55ff19ffecceecbfa16fa7b7ffcdfc7ff1765df2bf2ffcfdff3383cfbbf31afbe

theorem row2017_0 : rowOK 16 2017 support2017 0 1024=true := by decide +kernel
theorem row2017_1024 : rowOK 16 2017 support2017 1024 993=true := by decide +kernel
theorem column2017_0 : columnOK 2017 support2017 gate2017.mask 0 336=true := by decide +kernel

theorem safe2017 : Honest 16 gate2017 := by
  refine make (q:=2017) (d:=336) (image:=support2017) (mask:=gate2017.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    by_cases cut0 : i < 1024
    · exact row_part row2017_0 (by omega) cut0
    exact row_part row2017_1024 (by omega) hi
  · intro i hi
    exact column_part column2017_0 (by omega) hi


end Window.Exponents
