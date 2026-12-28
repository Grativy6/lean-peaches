import Meters18
noncomputable section
namespace Window.Exponents

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2000000

def gate2729 : Meter := ⟨2729,1364,0xca6dfcff5bdda56b1f7d7bc659f6674c35e22fefd7dd71675ed7ffe17292bfe27e3fbe5f0df3d5ecff5e76fbf6edaf935d6c76dcfb55d577eee7c963bcd8fe3ebe9bde0e32fdd9f5e2da0b7ac263b9c6e777f93cef01f4ebefdbefbe03f363fafd2b0c6dbffbefddeb9fec8dce6dcfff473ffd1bfb6cd36de4813e37b71ff1d70fb732fcbcc2d7d7f5cd4f9546fbe8f3a632ef8a256ccf9ddea44a777b68677fffe6a5d5dbd5d9df1ffff⟩
def support2729 : ℕ := 0x7bdbf1963cf7b3e9c7b8d79f6bcd367edffbe92b7bfff1d5c98ea61d757f0ebe9afeefced37bd359eba3efd079b075fd5edfc667bcdf22eb673e7bdc96ab6dfee2fdfe4734f03eff657967e2ff543c94d509dd2e7fc95aa1b7c76d878b79bf2fc9e2f1da679f4dded43df4fb9ef78acddff3ffa3ffe87378c89b86b9fde67d6cf77729f47921bb29e7dd633e29fe4f3b54937d110917dd3df595a6bb9a7b95bfaaef4f6b77547758fde7ad8b0c37f71da3d12e8efbefb7f8f1f9c792bfff07c8fdb247ccaf9bf14f77a9da106d9d1bfe7f4b53bfcff7377f9a6f4ccb66f3b7eef37ead1fe8cb0fc37bdfb4ffd3f1a70dc7ae7d75f9fe9362fffacdebd5e60cf87d3a5fb59fa7f77d6796bedff146aad2ddcf3efdfbedcf9a5d7f3ffc8cc676bfff7ebc3799b1bbb768dc155dbead3b247bb3af69bfbf5d8dbbbdebfa97e7d1ea8abeebbdfb0eba7f973ecedb9bcb7f1ffdd3d7efb6

theorem row2729_0 : rowOK 16 2729 support2729 0 1024=true := by decide +kernel
theorem row2729_1024 : rowOK 16 2729 support2729 1024 1024=true := by decide +kernel
theorem row2729_2048 : rowOK 16 2729 support2729 2048 681=true := by decide +kernel
theorem column2729_0 : columnOK 2729 support2729 gate2729.mask 0 1024=true := by decide +kernel
theorem column2729_1024 : columnOK 2729 support2729 gate2729.mask 1024 340=true := by decide +kernel

theorem safe2729 : Honest 16 gate2729 := by
  refine make (q:=2729) (d:=1364) (image:=support2729) (mask:=gate2729.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    by_cases cut0 : i < 1024
    · exact row_part row2729_0 (by omega) cut0
    by_cases cut1024 : i < 2048
    · exact row_part row2729_1024 (by omega) cut1024
    exact row_part row2729_2048 (by omega) hi
  · intro i hi
    by_cases cut0 : i < 1024
    · exact column_part column2729_0 (by omega) cut0
    exact column_part column2729_1024 (by omega) hi

def gate3907 : Meter := ⟨3907,3906,0x1adfb755dbd1cb7aa551f8eb0fabeefdbc6e555dbee314697c31f75fc5138cfb0e517eb1deedb46d2292b3349f37a254361fcfd577da5f35d67619caf6bbdbdb73ec2cf4bbffd018cfc6582ff7db6fb6f8a932e77c75684deb9d97efdeb87386fd63eeefc1f2edff7bfe4f7ffbf8edf7eea7e78cbcb31fb0aca54a6eba4fac0fdf1f91ef77c79eccb6d7d7f8df59b3fa79e58a21354d63fc259b55bdfd9f976a776bef105af97699febb4c6d37fc96dd2a668eeedf7454316f673fa5bd3e81be6f63ae7d9c7fe9796ffc4ff92d91777eadb717ff69f175ab8ba71a6341e50ceb52ed87a9cb7ece75a07c6bef397f7f3c8ecc28ffebca3bfaee52bf18fde2cf3e5a236b46b9ab754a8f6c97e0fde72f77b7bddf87d8d2ed15cec41e2fdbaac9144361dfc38dfd576fe5bfd9d5fb70adf5d9f3f4feae9ef9fbef616d7bfdf9b9d74fe353ddec4b31ff7a7f29ffdfbf738377feef21feffff56f7bddb3d9b7fbf5bbafafdb9f69fb4ba777ee731a8f41ede808ef6a36629376a8fadbd2d30d839beddea7eb0de5eef0b34ee7ff7e3a7dbb5f06e88d1fceb16d5deef6dae0386ce6fdff27bf2a47f7f3c7adf55153ccf9dafde9dbd1fc3fae3d9f38bdf77f66fb66391bfbe96be35fea5c3726d2eafd780dd717f92b17fceb6cee7bf1cdbd767d3227cf95add961fffff⟩
def support3907 : ℕ := 0x7f9df67b9fbbf0edbb7f2611df5f525837c6acd6e784e73cb49b76c4f9baef243ddbfa64ab7cef27ade027e8edffed1b7fbf612dfdee77abb98b2c188f166d7f6e5fcebbef2aacfd173f64151f1d9bc9abef3ebfb68ceca53953cbe417f873bf798f4aef743ac1cee79be79d8f197375f3ee996d1fabe436f96ffd9649af9f3dac9958fec4f29353ef9347cff79fdbaca1d11e7251bfb9444fd4ddb68ceef2e8a7469cfd88fb4f6e4e6ffde28f1871f937e8adb09fa2971e78fd7af5c07cdbecbf1b9b35ca93f027df1ef07bbe3acd3ffd3cbbc8290df9b22ef61fbd9b7f3bb79fddc432dffffd5557bde87f384bbd4bd98f38ebaff9e515bc5bbedff5b7efa5431939ef7fae60afd3e08f17ec5d9bbfbb65b3e7bfd2b5dd9c527f7f7550a78bef5362aff733ffa8f273aa51797b2db28fef60faad73871fe0d6fffe953ffe394786ff7cf6ca9e6cfbf582d2f8fe58f49f62b7fd24bed3d75963f5817ffcbb687ef0a17d8ed6ee7ff69b59e7baf4de59def5d4fdf467cff7cadd07e876ed7fdd5f91b37df5ec79ec75bbdf30d77326d9ae4b5f390c2cef5eb7fe7f0aff777cd66eb359fdbbb3e33bfceddc79fb32b56eeebfdbcbef7fbd6f3edff69d6d375f1df9e7933fe577a3e5b6f247e8eafedaf9370fffcb7b6e8597bbe87221b69ca798b9bb9f1f19fcb2bbf

theorem row3907_0 : rowOK 16 3907 support3907 0 1024=true := by decide +kernel
theorem row3907_1024 : rowOK 16 3907 support3907 1024 1024=true := by decide +kernel
theorem row3907_2048 : rowOK 16 3907 support3907 2048 1024=true := by decide +kernel
theorem row3907_3072 : rowOK 16 3907 support3907 3072 835=true := by decide +kernel
theorem column3907_0 : columnOK 3907 support3907 gate3907.mask 0 1024=true := by decide +kernel
theorem column3907_1024 : columnOK 3907 support3907 gate3907.mask 1024 1024=true := by decide +kernel
theorem column3907_2048 : columnOK 3907 support3907 gate3907.mask 2048 1024=true := by decide +kernel
theorem column3907_3072 : columnOK 3907 support3907 gate3907.mask 3072 834=true := by decide +kernel

theorem safe3907 : Honest 16 gate3907 := by
  refine make (q:=3907) (d:=3906) (image:=support3907) (mask:=gate3907.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    by_cases cut0 : i < 1024
    · exact row_part row3907_0 (by omega) cut0
    by_cases cut1024 : i < 2048
    · exact row_part row3907_1024 (by omega) cut1024
    by_cases cut2048 : i < 3072
    · exact row_part row3907_2048 (by omega) cut2048
    exact row_part row3907_3072 (by omega) hi
  · intro i hi
    by_cases cut0 : i < 1024
    · exact column_part column3907_0 (by omega) cut0
    by_cases cut1024 : i < 2048
    · exact column_part column3907_1024 (by omega) cut1024
    by_cases cut2048 : i < 3072
    · exact column_part column3907_2048 (by omega) cut2048
    exact column_part column3907_3072 (by omega) hi


end Window.Exponents
