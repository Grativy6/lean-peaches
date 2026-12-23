import Meters02
noncomputable section
namespace Window.Exponents

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2000000

def gate4993 : Meter := ⟨4993,624,0xe037b7d6d6fdb779c7375a3e6ffe99aaeeb7dbb69593c9e0f66a41c8e5b72adfcb4d9b3977bb786b4ffd3bd9efddfcfef5f7ecdbd8362659bff57733bf7bd68e333f2fe864fffd99b9e5c913ffff⟩
def support4993 : ℕ := 0x5e72216f6b9f6df32c8096bd3b5eb50c89efe95f9ff016ff17e09cb97b1dffdbde822dedd83474ee7ebfedd4f2acf9f6ec85815fbfedd7fadd19def1c34fbbebe964fe753ae367f5dfffb1fcf87f4fb4fd93634d1bbedfecca7a14abd8b9cea9f7063caff991e5769b3df15b7faaff3f65afad5247b5dbdfdfaaefa7db2ff15db3de1a5ab5fe6ff426f83dd7ff6af3f02f5a97357f8c6e4d937d6fb66d7c7ff247842f317bbaa64eb106d27dfa3ffeef6668d741cb6494f5eb3f0efd96e96ba3f6bec3875dd2ffbfd7b7efe7eb3db290ba09e6fa01c6d2d5636e5f56f4692eede7b0741615d4c588b7b7b5acfc58ff9fa6f60df0afe7bff8acb28ff773353df68dcdfeecfaeefee37c7c3f7f6ae9f95df65f0dc4e1cdafdf37d92c9d74bf34bf2b7edffd1d97fb3e9fd9b79715415f7b7f1c75eb51fe4f7ade3b0de66fbb2fb2fdd7f3c6ba7bc36dff5ced996bfea6bf6c773de4e7cf2ce76eacdbf58f7e2cde5cbac5c1bbfb4ebfedef797fce3182b91e5a6fa5eb66fedb8e3230cbbddfeefddd2ee598fdf2fedefb2d25dea9dbe6cdbedd9ceefff1cb8feeee479ceba77ff6a21bee6fb65eaae3bb5fdd5fe2472a46deb71fdc5fcbb03ae3b86df78e98eea5ed5abcdfe73f81f59bf2f9715ebb3fef8ad7c9f5b5cbff0f274facc7bdf2bbf7ba070fcf79cdb55cadcbe8ed93dbfbbb7f240fbcfae9afcfef6df7976ff6e28fd29dbc3ff57acdd39db740bbbdbfba2e3dd6cfabffb712f7d74d78bed99286fc5aff7b9c6d5efceeaadaf5fbdf87fbe53f1f81d95e769dacf41f7a6796e7b20eef50a9b777e5b00fbaaf7a6bb776a10d7be965a4176b1e4bd661f4ded9df70112efced2c466603dbfd57c7e9f13dab96

theorem row4993_0 : rowOK 16 4993 support4993 0 1024=true := by decide +kernel
theorem row4993_1024 : rowOK 16 4993 support4993 1024 1024=true := by decide +kernel
theorem row4993_2048 : rowOK 16 4993 support4993 2048 1024=true := by decide +kernel
theorem row4993_3072 : rowOK 16 4993 support4993 3072 1024=true := by decide +kernel
theorem row4993_4096 : rowOK 16 4993 support4993 4096 897=true := by decide +kernel
theorem column4993_0 : columnOK 4993 support4993 gate4993.mask 0 624=true := by decide +kernel

theorem safe4993 : Honest 16 gate4993 := by
  refine make (q:=4993) (d:=624) (image:=support4993) (mask:=gate4993.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    by_cases cut0 : i < 1024
    · exact row_part row4993_0 (by omega) cut0
    by_cases cut1024 : i < 2048
    · exact row_part row4993_1024 (by omega) cut1024
    by_cases cut2048 : i < 3072
    · exact row_part row4993_2048 (by omega) cut2048
    by_cases cut3072 : i < 4096
    · exact row_part row4993_3072 (by omega) cut3072
    exact row_part row4993_4096 (by omega) hi
  · intro i hi
    exact column_part column4993_0 (by omega) hi


end Window.Exponents
