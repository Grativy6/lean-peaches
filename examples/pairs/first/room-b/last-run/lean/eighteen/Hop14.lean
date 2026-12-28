import Hop13

noncomputable section
namespace Window.Hundred
open Window.Exponents
set_option exponentiation.threshold 16384
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

def ink163 : ℕ := 0x7cb5d5fbff3c6bf713bfea88d2bdf751350ff5f37
def card163 : Panel := ⟨163,162,ink163⟩
theorem slab163_0 : block 15 163 (2^210) ink163 0 163=true := by decide +kernel

theorem safe163 : Sound 16 card163 := by
  have room : (163:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 163 by norm_num, show 16<163 by decide,
    show 2^162 ≡ 1 [MOD 163] by decide +kernel, ?_⟩
  intro x hx
  change x < 163 at hx
  exact read_block slab163_0 room (by omega) hx hx

def ink1783 : ℕ := 0x57bdf6faa74dfe872f8df2d23979babee7a1673a4e9d8f5f46719ebe95fdad6dffc68f4a3ad5b3dd6b3732fe6306f2af77fc5579b83d77e65a9cbffbd6cab2fcbabcb6abbaf56be7c166f19f2f085570b9e87a89fe8dfde7adfdf368d3b2f1fadf1afed73afccf6f75dfc5b857f7ff55f7f7e79eb7bf1e6c3d1ae7759d6fa4c2e9b25733f05b6debd23f4cffe132efeffc16befcfaed4de8ad3c2c3f4f37ddafd06f3aa8b13725ffcbaff0c51cde58e9836f7274b3de95dfe37e7feffe92bf5fefd38ab9d7a4bef19fbebd274f1eb54ec67b7aa74b8bfbf0e387bbe37febbf
def card1783 : Panel := ⟨1783,891,ink1783⟩
theorem slab1783_0 : block 15 1783 (2^210) ink1783 0 1783=true := by decide +kernel

theorem safe1783 : Sound 16 card1783 := by
  have room : (1783:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 1783 by norm_num, show 16<1783 by decide,
    show 2^891 ≡ 1 [MOD 1783] by decide +kernel, ?_⟩
  intro x hx
  change x < 1783 at hx
  exact read_block slab1783_0 room (by omega) hx hx

def ink2593 : ℕ := 0x1d3b775d27fe5a4ec0b67457f1569bd8f7fa1cf66fffb9fa7f4d9cdfb6dc0fbf2cbef7b6a5e2dbee8d9dab7cfd373d7b3b36bf7e2fdb949066d6bb6f94b73ea2fc0bdf7d17fde4be5699947adeb165a83375f5273bcc6fbe2fffc7ba59f07be7b4af71db564b0feb30eeae07bfd9eef3f37ed1ddc977c53bbee0fcbe3bf477ed95dee70da1cfefbbddddb6b597f77f479fff7af2bdf678fb0b8e73b5eafe99d4fec3bafd6fe6dbfbfc9bf37a076a0bea7b6aa7e1f7f6c5e5379755a7d7adadecb1b177df9c763b3bfd8bdb7fda31aae9917f0bd6aae0fce989ab53bbbfc0dfa212ab0f1cbdfc8b9fdd899fdabfd41776cc549fb2bcfb560e7dd7ff971a76e7fc75c8ceafd62d5ced2c9625e6b53ff94a0e15d7cfdef5952f5f46050be78fcfdd9369ebfbfaf2fffddeb48bbc8f9fddfd1fc737097e6589f77dc77853be3bc97c1eadf8f3f
def card2593 : Panel := ⟨2593,81,ink2593⟩
theorem slab2593_0 : block 15 2593 (2^210) ink2593 0 2593=true := by decide +kernel

theorem safe2593 : Sound 16 card2593 := by
  have room : (2593:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 2593 by norm_num, show 16<2593 by decide,
    show 2^81 ≡ 1 [MOD 2593] by decide +kernel, ?_⟩
  intro x hx
  change x < 2593 at hx
  exact read_block slab2593_0 room (by omega) hx hx

def ink3079 : ℕ := 0x7f667f539fc54aec28eea22bc5d26f7dfa37dc9564fea58e7197baaaff0e87aefee7fc38a7be9ce7177cd293d852ff24f6f5ff1954dff7bc2b86f8bbeb467df9142e189fcec7763f5bfc953cfb9efbdf5bf15eff1f87e0addcee6c08eff557f6b3c57ea927e9ee832dedf3fa6fd1b9ed27d37ab7feb3ff1a2a40faf7fdf11cff4bfe9f5c958df146f8aff3776bd776dbbcec60f3f6cb75fe9d67abfbacb5b4cfc1f0e956a9dfeff87fd7fead195f2dd7fffdf9deffbed0db6afebeaeee3dd19fff73bbde9b356ffd2f1b6a2678eb6de18d3affde9ffffec38739d76edfffc9ee6759d55e87b9f3d1d7bcf97e4e6757e49e9cd7c77ffe1f0704d276afcd752f77bfba5ff57f31c5b2c39943ba75c7cfe5e20c0d3ffe1f0dd4bbdf7ccca6a8b6b3d8c3f4c7dc5b9a0d96107f89d8fef65e4d9904cfb92fa5bff4b1e6f2edb372e807e1daf859d7e77d71f36b7b86f759607f8f8f79fab5f5de9c38df184ab94e717fc6bfffda7bec7dfef3a67345df9c4be5a19dbff79cbaf3dbff8fbf572b21f397
def card3079 : Panel := ⟨3079,1539,ink3079⟩
theorem slab3079_0 : block 15 3079 (2^210) ink3079 0 3079=true := by decide +kernel

theorem safe3079 : Sound 16 card3079 := by
  have room : (3079:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 3079 by norm_num, show 16<3079 by decide,
    show 2^1539 ≡ 1 [MOD 3079] by decide +kernel, ?_⟩
  intro x hx
  change x < 3079 at hx
  exact read_block slab3079_0 room (by omega) hx hx

def ink6481 : ℕ := 0xe7ee7c96ff2f08fcfd29ed6b3babfd75cea67ea0e91a53d8f2effa625f3e3ecfadc3efcfecf7fdae399058fb727e74fb709b3fc56672cef8034db5df7debf8a8bbb737679f99bf9c564d7f34c4afcbe74eb03f6dba7adb30cdffd7db0ebfd5e79125bfdbaa6c5cd14f39f1e37fffa71afec9f360df04f7d455fdbfbfeccfef7c7fab77eeed5f5bddfb9e54df256b34ea1de34412ce7f37d2bcf7c3e7fe0859d26d57054dd82dbc5f5dcefeef31dacb3bc5b9b96578f9ebefa6cbef62bfd78e65f92b7fe32bbc5dbcb9ae6eede7ceb673961eadd6fa1cfe2c8af42f5fc74bf18e7796880a27202efdfbadfb9544f9ad386d689bf8e62eae67987e6fccc847b7db5db6becea47da559fdb7c8fc7df4f36bf1ff47666db738741de26ddbf1bf54df7dbff5fa516b62f9cfddb44bf8f65adb7d0ff7c7c011666df5dc4fdeeff05ef4bfcebc5efb6925fee5783e72ff96ffbdd3effbaa4ad9a9e3efff70b39bebeef7b7e4ab34e4eb9ff694ad33f64fba88f08eafdf73efd5af547bb81f94913b76fb96bfeb2bf5feb9dffb955fe1d7ae5ee947ec7615c8f3ba17f658affeec6fb36efb5d1e7f2fc697ece7070f86fdb5a771863a7636beb1f475b27cfb31d23b2ea5a0b693dfbe3b744e251da7e5c7cefd78fe5d6ccf7ddebed95ead6cc0e52b1e997fbe637ddbff887a66eefa7ef1fcbd1b9bd72df7fff2fbaa6fde1de31cfb5b89e88033dcd3170f792757ee8f9dbf93fb8b7c3b63df9afeff737f2ebebf7af63cb7eef1e341b3aabffc7f8b29feaae723a30078ef1de5d09efbbfcd3afd71fd9e2aff5ed947ddf87ee79f185fed1f43aff5fdbafb9d4e9f7f6b7cdfa4f6edf1fffc52fc5576be77ac2df76be2eeb5d974ef0dfa0d696ebfa678cc437df5c5bf97dfffed17bdffac0f5be9ecd7353e17c92e35f756f3cc3f636975f74ed3dfbbf6dff3ff6cfe2fee2d25fb4f0f69d7fdebab5ee987bd2efbd679e8b33435cbd7b5c36236cef7f6697fbd769bf587e613ff32c7eafbada4fdd9723fb64d95edebf3ceff7d6f96f2f7e6b375f9fc3ff0e7bf47ae798c6d4b3eebde0fec1e1fef6e5459e2dbbe73791afe39dbcbc9bd18de908fdc0c70f579eab357dd8db7f89e6fafcd0b5d967e43fa5f7f7e
def card6481 : Panel := ⟨6481,810,ink6481⟩
theorem slab6481_0 : block 15 6481 (2^210) ink6481 0 4096=true := by decide +kernel
theorem slab6481_4096 : block 15 6481 (2^210) ink6481 4096 2385=true := by decide +kernel

theorem safe6481 : Sound 16 card6481 := by
  have room : (6481:ℕ)^15<2^210 := by decide +kernel
  refine ⟨show Nat.Prime 6481 by norm_num, show 16<6481 by decide,
    show 2^810 ≡ 1 [MOD 6481] by decide +kernel, ?_⟩
  intro x hx
  change x < 6481 at hx
  by_cases at0 : x < 4096
  · exact read_block slab6481_0 room (by omega) at0 hx
  exact read_block slab6481_4096 room (by omega) hx hx

def group14 := [card6481,card3079,card2593,card1783,card163]

theorem set14 : legal 16 group14 := (include_one safe6481 (include_one safe3079 (include_one safe2593 (include_one safe1783 (include_one safe163 (empty _))))))

theorem paid14 : rejects group14 32433859254793982911622772305630400 3 initial=true := by decide +kernel
theorem hop14 (before : Tight 32433859254793982911622772305630400) : Tight 97301577764381948734868316916891200 :=
  carry before (d:=3) (by decide) (by decide) set14 (by decide) (by decide +kernel) paid14

end Window.Hundred
