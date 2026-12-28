import Meters14
noncomputable section
namespace Window.Exponents

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2000000

def gate59 : Meter := ⟨59,58,0x29227b947c3ffff⟩
def support59 : ℕ := 0x26ec7efc2f33f37

theorem row59_0 : rowOK 16 59 support59 0 59=true := by decide +kernel
theorem column59_0 : columnOK 59 support59 gate59.mask 0 58=true := by decide +kernel

theorem safe59 : Honest 16 gate59 := by
  refine make (q:=59) (d:=58) (image:=support59) (mask:=gate59.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row59_0 (by omega) hi
  · intro i hi
    exact column_part column59_0 (by omega) hi

def gate233 : Meter := ⟨233,29,0x1a27ffff⟩
def support233 : ℕ := 0x17e3f334d3b37bff954a5db1e876f2ec975fbdf271ffec578bfebabcfff

theorem row233_0 : rowOK 16 233 support233 0 233=true := by decide +kernel
theorem column233_0 : columnOK 233 support233 gate233.mask 0 29=true := by decide +kernel

theorem safe233 : Honest 16 gate233 := by
  refine make (q:=233) (d:=29) (image:=support233) (mask:=gate233.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row233_0 (by omega) hi
  · intro i hi
    exact column_part column233_0 (by omega) hi

def gate349 : Meter := ⟨349,348,0xfb09fdfbbe3b5333ef5cef6969b192e043ecd5eb925af63e3663fe7cc7d3fdcf7b4cddfefd4ce1b0ee9ffff⟩
def support349 : ℕ := 0xf5e7dff4dd4cb6bd57b11ebcf2d5faf6cf2c9ddaba7debdaf3bd569976ba7d4065e65b941ee9d7b6cfbefdf

theorem row349_0 : rowOK 16 349 support349 0 349=true := by decide +kernel
theorem column349_0 : columnOK 349 support349 gate349.mask 0 348=true := by decide +kernel

theorem safe349 : Honest 16 gate349 := by
  refine make (q:=349) (d:=348) (image:=support349) (mask:=gate349.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row349_0 (by omega) hi
  · intro i hi
    exact column_part column349_0 (by omega) hi

def gate523 : Meter := ⟨523,522,0x2b4fabc2dbf4dbb5e3c2ddbcea15fe673e95b0312752fd5bbfef90fb703f2dacbd3cbbb9278ee6e9b1cbcdd931ef1f3271dd5193ec02f7d9fc29fb37a6d5755ffff⟩
def support523 : ℕ := 0x2bdfdf1a5f4f4be0aba572c8cef7edf747de643eba759ded0a3db07b44afdfa37f3ef622f589c55aec7ceaa2a0621759d27d7afa76c3df3a74def9bcdd77ded8bff

theorem row523_0 : rowOK 16 523 support523 0 523=true := by decide +kernel
theorem column523_0 : columnOK 523 support523 gate523.mask 0 522=true := by decide +kernel

theorem safe523 : Honest 16 gate523 := by
  refine make (q:=523) (d:=522) (image:=support523) (mask:=gate523.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row523_0 (by omega) hi
  · intro i hi
    exact column_part column523_0 (by omega) hi

def gate929 : Meter := ⟨929,464,0xdff0e5a2ea6a1effbdb1ded731bd15b1ef5a97eb799b76fd43d4dddff1ffbf3a46e26fb83baedb35a7b53c5cf7b7d6effd372e2b64d7ab1dffff⟩
def support929 : ℕ := 0x11dabca5aaf7fcbeffdd71a550cb90dabb57be3efbb33ebfd8c47e5d5bab1617775daa47fd68796e2fc7efbe7ba8f5fba3ff9ef1d3ce75ff38dfbb277c57446c2aaef5fa5bbdb64f7575efbffd853d7e47c2bdff5ec6cfbebaf6ff833fb6bf14acbcaebeb145fb65bfeb7f2d7873f9a41eef1cf97

theorem row929_0 : rowOK 16 929 support929 0 929=true := by decide +kernel
theorem column929_0 : columnOK 929 support929 gate929.mask 0 464=true := by decide +kernel

theorem safe929 : Honest 16 gate929 := by
  refine make (q:=929) (d:=464) (image:=support929) (mask:=gate929.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row929_0 (by omega) hi
  · intro i hi
    exact column_part column929_0 (by omega) hi

def gate1451 : Meter := ⟨1451,1450,0x1467727bfe517ee16eec4537be37afcec78d5f3bf48afc7ec625fbdb3ffee87e835ff6e379dd7e50f7f88aab53f7f0cef96d49b9e60aea22cfce8cfd4bd4fb67fb999f3ff77632f1bf7aadb470ef4885996bdaf7e976a13ddffc7cadbf4bfd6b7ddb75a78ccd77fcc34faefe7fbeffd4bf6869ff3b85871be75686f8b19f39336e9fbbf757f5f7637047f33ba3b0ddf75e5347fcebfe1b9b5fc93ca4ceebee6ba6af727cfc9fb3299214a3114d6e8dfbf59dbffffff⟩
def support1451 : ℕ := 0x29e1ff6d83affcf13237093f59ea6fc5136bf1f2166a6c733775bddb2af7f51957d5aacfd7a4fc142d4bde1c66d4e1ffbef50163fbfe853f7de1dafebfdaffb5b9ff76c91cb4c07f7d5f765fcf7f60cdaf4af75bdf3c34757fff7133bdb2cfb55695fbffa8747aab83eb4fce8f0b365ee268229f2553bb46af73a57f72f674c0ad3faef37c7fbfacbadef7a77d9a49f93b36dcfddffb85ff21eff54f78f7ffea1e686abf6f75feab0ba51ea6d5fbbfdfbedf6dde3d6

theorem row1451_0 : rowOK 16 1451 support1451 0 1024=true := by decide +kernel
theorem row1451_1024 : rowOK 16 1451 support1451 1024 427=true := by decide +kernel
theorem column1451_0 : columnOK 1451 support1451 gate1451.mask 0 1024=true := by decide +kernel
theorem column1451_1024 : columnOK 1451 support1451 gate1451.mask 1024 426=true := by decide +kernel

theorem safe1451 : Honest 16 gate1451 := by
  refine make (q:=1451) (d:=1450) (image:=support1451) (mask:=gate1451.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    by_cases cut0 : i < 1024
    · exact row_part row1451_0 (by omega) cut0
    exact row_part row1451_1024 (by omega) hi
  · intro i hi
    by_cases cut0 : i < 1024
    · exact column_part column1451_0 (by omega) cut0
    exact column_part column1451_1024 (by omega) hi

def gate1567 : Meter := ⟨1567,783,0x557dd28a53d6fe7be9f2b9cdffefcf7ef9976edadfedff2ebd8d8b5fb0efb73794dcf6cdd4cf7177a1b7effeada7a61a287ecfcb84fd5c86f6fd88ea144fd2f6bba386fa3e6b9d357af3be0fa3bfff2de79dbe9270fd451b72f76bfebddfe9e7ffff⟩
def support1567 : ℕ := 0x4dbdfb1e239ff4feaef1f75f59655d4bf4be82ac5c772fdf74fe9f8da0feff44d833fb9abe97b3e6edffec09e37f8d8fda6b79afe06bfbda6a91eef2f7d79b6af6f5deb7fcfe1f89cb66fafc7fcbd102c7fe0b66bbeabeb49ef8f7edbff234f45ddfae6916d1c9513edfad01fe9fd95eb7666564f0bd7efd345ddced7e0f66d7b7ae39fb546717cfcfbdfb819eb9e77b37977c87dffcf9ab7e341ed5a747036e5f3bbec188b37dc6a97f99da4dbc9e5e4ba9c1efdf4ceea226ceb58dce67bb73ef8f5fb7

theorem row1567_0 : rowOK 16 1567 support1567 0 1024=true := by decide +kernel
theorem row1567_1024 : rowOK 16 1567 support1567 1024 543=true := by decide +kernel
theorem column1567_0 : columnOK 1567 support1567 gate1567.mask 0 783=true := by decide +kernel

theorem safe1567 : Honest 16 gate1567 := by
  refine make (q:=1567) (d:=783) (image:=support1567) (mask:=gate1567.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    by_cases cut0 : i < 1024
    · exact row_part row1567_0 (by omega) cut0
    exact row_part row1567_1024 (by omega) hi
  · intro i hi
    exact column_part column1567_0 (by omega) hi

def gate1741 : Meter := ⟨1741,1740,0xfed7f6fb38be97ba111ffd88f682fdcdefe9fcdfee3d1e20f87ffdb3abf5bffabda6bafede9ea5bc06d566adedb6b446ba21933ff71efe7e8f7de587fe983ee2bd6cfa176d7727bf7cfdb39eff64fdc7f953c8b6965edb7db3fefeeef25dd92ed61f7e7adaf0f64694fecfaf87e557f737f15dd17ca18bbb5ee22ae0e6f857ffea98366fd0c15be8de2bf39eddcec5fbd38e6e2d1afba1bee9a83ff6afe6b7acf39d59a6f7e754fccfaf58e4fbb92cc4c9ffda89ea6ffffeb5bde10b1b88585d77bbb71dadf6ec5ffff893dde5628fbc67dc773cd456375ffff⟩
def support1741 : ℕ := 0x15d0d55a778a7bf7fe97b8dcfbf99dcbe0fc77f9f4cd56ed878ff74e3ff2c62f33df6caefaf8c56eefddff976b57139ffaf623d0b35397078b3f98dcce93ff937b34d3bd22cba4f0dfffd276320fdae4c9b570fad9a9965a766de4beffc7712daa47dfd1bc053fe63fcdddfbfdfef94adbbc9e73fa5afb2381534b77b7079de799bfdbf1cbc5d98eb7059cfa5c4fb7a6b76ffed8c7f7727673174aa1d5dafa97f55ff6ef7afdffb99de8f15edbb6c7ebbbde5bdb5d0f2badbb3d9737eaf95532565f3767dbdfabedfed5e8dbaf8f58b66fc9df7f99d7977517be

theorem row1741_0 : rowOK 16 1741 support1741 0 1024=true := by decide +kernel
theorem row1741_1024 : rowOK 16 1741 support1741 1024 717=true := by decide +kernel
theorem column1741_0 : columnOK 1741 support1741 gate1741.mask 0 1024=true := by decide +kernel
theorem column1741_1024 : columnOK 1741 support1741 gate1741.mask 1024 716=true := by decide +kernel

theorem safe1741 : Honest 16 gate1741 := by
  refine make (q:=1741) (d:=1740) (image:=support1741) (mask:=gate1741.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    by_cases cut0 : i < 1024
    · exact row_part row1741_0 (by omega) cut0
    exact row_part row1741_1024 (by omega) hi
  · intro i hi
    by_cases cut0 : i < 1024
    · exact column_part column1741_0 (by omega) cut0
    exact column_part column1741_1024 (by omega) hi


end Window.Exponents
