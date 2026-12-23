import Meters05
noncomputable section
namespace Window.Exponents

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2000000

def gate271 : Meter := ⟨271,135,0x2b4964ca293bcbb9dd7d67badb7a4bffff⟩
def support271 : ℕ := 0x6bb7fbdaa0b7b9effd9fb4aeefacc8eaa6c7fed9dd57d42a099d5653f3b992a347b6

theorem row271_0 : rowOK 16 271 support271 0 271=true := by decide +kernel
theorem column271_0 : columnOK 271 support271 gate271.mask 0 135=true := by decide +kernel

theorem safe271 : Honest 16 gate271 := by
  refine make (q:=271) (d:=135) (image:=support271) (mask:=gate271.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row271_0 (by omega) hi
  · intro i hi
    exact column_part column271_0 (by omega) hi

def gate811 : Meter := ⟨811,270,0x3dac9fd6756a7dc68d587aa9fe2a948f912f63bfb0debe913c2fdfbea3ff8ea7ffff⟩
def support811 : ℕ := 0x23377858f2fa3bff2fa6da92dffaf59e27edf7f657426ff62a1755fed99fbbf3e7ce5aef7c3afb6f7f5d76d1bcf6f18fc321ad444d790da5d2bbc717fb53d38ff4e7bfc69b779ded8b31e73ebcda820797e99dda65f19ffcee279961cbfe5e96f797adbefd7

theorem row811_0 : rowOK 16 811 support811 0 811=true := by decide +kernel
theorem column811_0 : columnOK 811 support811 gate811.mask 0 270=true := by decide +kernel

theorem safe811 : Honest 16 gate811 := by
  refine make (q:=811) (d:=270) (image:=support811) (mask:=gate811.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row811_0 (by omega) hi
  · intro i hi
    exact column_part column811_0 (by omega) hi

def gate757 : Meter := ⟨757,756,0xfffef8b558d3bab5db3e333d67362dbeb99df529ffbf4d17cd10acbe3d8f7fd55677cedf3ccbfe06ff1de2e2d8bd8fbe0ef7709afbbe0a92e4feae9de3c4a0efa077e1796b77437e6e9ff5e978e5636dcddd6259abcb6c074d5a35e59ffff⟩
def support757 : ℕ := 0xfee7aaf6c5b8fcc034996875f67fbf15af4818958e7bbdf758baef77cf70f8bdecc9fdfda1e9ffdfc59ebedfe3f78bd63b87ded799953acba4fc7f3665aa13ebf1b333ab18eb5a1babeb76f7ac3fff33e4ef4f0b32fa5561dee4507c363bf

theorem row757_0 : rowOK 16 757 support757 0 757=true := by decide +kernel
theorem column757_0 : columnOK 757 support757 gate757.mask 0 756=true := by decide +kernel

theorem safe757 : Honest 16 gate757 := by
  refine make (q:=757) (d:=756) (image:=support757) (mask:=gate757.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row757_0 (by omega) hi
  · intro i hi
    exact column_part column757_0 (by omega) hi

def gate2377 : Meter := ⟨2377,1188,0x37a7cbf7d67f7adfb7a2f72d019de37b5fd7aa56fc2e8ddadf57cef363d9bff6ad8e5bbe26b8fb67a4fcb0acb5dc7f1a7bfe9e7e9b83abfa2fbf00725ef7ea6c86e0ffff02d6bb68af7efa29f2d4bbedec776832662ff73f2ee3daf472e6dfe79f7b0967fe5d35dfbdd99efef9faf29fe866ce882fbbfdfeaf63fadffe9edd77d73db75747feb690d8feef0f58fdabf97f7a3ffff⟩
def support2377 : ℕ := 0x1df77658bdff2ea56b7a58ed68f4d9f6e69cd39bb6acff8a1976fffe7726e1ff718fd1e7f9dfb92305735e4e90fd399f87f76d5fbffeb5af4f15be02fdabc26edfe45365ee3b3abf65bf75eddfb8b24b8f7bef6bd67bfd30f89d5cf5bcffe77dfaabffe5e3df3dfd9cdd3765fbe1ffff3f77af4b77ae35b6ffad52ee5df2737bba7f9076692feb97e55497abbd3e9d771ef2d7c6fde36768ffefb5a8b5cf8dedeafd9cc3fe67249ea5baa5fdeb74b56726cfed3fbe5f7b2c3b1cba9fab5cb8dd7373d82b3f395dabd1faad76a6dbd1efefcdffb2259aebcdb0c6d0efdac97dcbfc37afed6b14aee6ad9f568ae9b7ffada6e7b33165ce9a7719b451b8f8ffb637b1f7076e6afd5adffb1484ef764efeb75d5abd6f2fd3b07db1d7d304a383d0f57cb67d7fd6153e57bf7

theorem row2377_0 : rowOK 16 2377 support2377 0 1024=true := by decide +kernel
theorem row2377_1024 : rowOK 16 2377 support2377 1024 1024=true := by decide +kernel
theorem row2377_2048 : rowOK 16 2377 support2377 2048 329=true := by decide +kernel
theorem column2377_0 : columnOK 2377 support2377 gate2377.mask 0 1024=true := by decide +kernel
theorem column2377_1024 : columnOK 2377 support2377 gate2377.mask 1024 164=true := by decide +kernel

theorem safe2377 : Honest 16 gate2377 := by
  refine make (q:=2377) (d:=1188) (image:=support2377) (mask:=gate2377.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    by_cases cut0 : i < 1024
    · exact row_part row2377_0 (by omega) cut0
    by_cases cut1024 : i < 2048
    · exact row_part row2377_1024 (by omega) cut1024
    exact row_part row2377_2048 (by omega) hi
  · intro i hi
    by_cases cut0 : i < 1024
    · exact column_part column2377_0 (by omega) cut0
    exact column_part column2377_1024 (by omega) hi

def gate3511 : Meter := ⟨3511,1755,0x7cff91fafb77ddfcdaf5b7f53e9eff6b5dffab25cfeac6fc0f7a7ee7cbeb071bee6db9ff6feac5bea1ea78f42e62792c1b5d1f7ad90dbb17dfeaf23329edf97f73ffa0dded73bd6271f6fd634f9ffe98ffdf7f96fe33f0248cffb9f65d575cfeaadf92f975fa0e614adcf676d983df73face69537037f8b175f10abdf7b8f3dd7ae8efb2e9f7ed55c5b73d58df1dcfc33d9cedfa4a7caab6fc9839f7fff73ffa49fb782d5fd6ea6eeade647ef75b64e7ad4fc365f7646a16fa3fefa045fb8d395b66ff4ffffe2e734f76bfeddf167f2bebe7fcef7fff3b15afdffff⟩
def support3511 : ℕ := 0x736f1efaddf4ce77696bb6dbf7f56cfd9568be7ef5e04b7c7d7bfea323ea59f8de8fb6f1537cec7becd7f4fa23ec77f77cffeeed9c9fdef997a47d7abf797ce8f60ffffef0fb3fabf3dfcff5a4eb7528e7e3ef62c0371661dadbf97defe57dadb3ed7eb25e66c8eba0b4e72dfcd3df56ddac3101e3ccda976ac5eaafb3f7d4bbf89b5f4ef4bdee0edccd2d67e7ad93e60631ffbd9fc9fe7ead4edf43eb5950e856bfa67cdec37536daced1f045ffb6cf38cea0a977f0d5d7bf637efc69bffbf4dc63c9b9c7c571f5fe7ab1f959e15f271bee9c8ff73c379bc9bf87fee99f6e9faf294f6faf667fcab4d63adf15f7fd3bf5fbf902f5da8ba7da8f8c6faf4caefd9fdedf9a1da3df7a7b9ae75fe69deb95e3325e59bf1b9efad2fd0567914c113549ba8fe44fdefdf63d0df7bf62c55df259dd77bc5e6cc5a77bcdefdbba81a47efc4d7e8fbcdee3d597f2fb955eae5af55ed3f0df75e9b367794bbcadf7c7a484606e2fdcb2b357fc1c693e7fe47776edcf5f36f2fb6f677bf8fedfffdf0ff23ac777787cb66d665a15f7edd9e7fda6e0b5a7b0dafb663179bf7ffb7bf5b4b5a69d51a7ff5afead6defa5cf5dbbdde5faef1d9bef4dabf6

theorem row3511_0 : rowOK 16 3511 support3511 0 1024=true := by decide +kernel
theorem row3511_1024 : rowOK 16 3511 support3511 1024 1024=true := by decide +kernel
theorem row3511_2048 : rowOK 16 3511 support3511 2048 1024=true := by decide +kernel
theorem row3511_3072 : rowOK 16 3511 support3511 3072 439=true := by decide +kernel
theorem column3511_0 : columnOK 3511 support3511 gate3511.mask 0 1024=true := by decide +kernel
theorem column3511_1024 : columnOK 3511 support3511 gate3511.mask 1024 731=true := by decide +kernel

theorem safe3511 : Honest 16 gate3511 := by
  refine make (q:=3511) (d:=1755) (image:=support3511) (mask:=gate3511.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    by_cases cut0 : i < 1024
    · exact row_part row3511_0 (by omega) cut0
    by_cases cut1024 : i < 2048
    · exact row_part row3511_1024 (by omega) cut1024
    by_cases cut2048 : i < 3072
    · exact row_part row3511_2048 (by omega) cut2048
    exact row_part row3511_3072 (by omega) hi
  · intro i hi
    by_cases cut0 : i < 1024
    · exact column_part column3511_0 (by omega) cut0
    exact column_part column3511_1024 (by omega) hi

def set2 : List Meter := [gate271,gate811,gate757,gate2377,gate3511]

theorem safeSet2 : Safe 16 set2 :=
  (safe_push safe271 (safe_push safe811 (safe_push safe757 (safe_push safe2377 (safe_push safe3511 (nil_safe _))))))


end Window.Exponents
