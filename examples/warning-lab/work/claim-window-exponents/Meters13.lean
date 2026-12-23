import Meters12
noncomputable section
namespace Window.Exponents

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2000000

def gate47 : Meter := ⟨47,23,0x33ffff⟩
def support47 : ℕ := 0x243f98af77d7

theorem row47_0 : rowOK 16 47 support47 0 47=true := by decide +kernel
theorem column47_0 : columnOK 47 support47 gate47.mask 0 23=true := by decide +kernel

theorem safe47 : Honest 16 gate47 := by
  refine make (q:=47) (d:=23) (image:=support47) (mask:=gate47.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row47_0 (by omega) hi
  · intro i hi
    exact column_part column47_0 (by omega) hi

def gate139 : Meter := ⟨139,138,0x3fe2d7cffc4938fcd3332823ac9fe6bffff⟩
def support139 : ℕ := 0x56d67e65ae09feace7fde0dffaf0d9f371f

theorem row139_0 : rowOK 16 139 support139 0 139=true := by decide +kernel
theorem column139_0 : columnOK 139 support139 gate139.mask 0 138=true := by decide +kernel

theorem safe139 : Honest 16 gate139 := by
  refine make (q:=139) (d:=138) (image:=support139) (mask:=gate139.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row139_0 (by omega) hi
  · intro i hi
    exact column_part column139_0 (by omega) hi

def gate277 : Meter := ⟨277,92,0x6ffd5e61b9a9d5f7ed1ffff⟩
def support277 : ℕ := 0xd3f1f25b91ff397fbae074c077ff78ed6d2cdd7ccbdb67e1f9ef5376676699d1f2f97

theorem row277_0 : rowOK 16 277 support277 0 277=true := by decide +kernel
theorem column277_0 : columnOK 277 support277 gate277.mask 0 92=true := by decide +kernel

theorem safe277 : Honest 16 gate277 := by
  refine make (q:=277) (d:=92) (image:=support277) (mask:=gate277.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row277_0 (by omega) hi
  · intro i hi
    exact column_part column277_0 (by omega) hi

def gate599 : Meter := ⟨599,299,0x75e5b3f9eacf7a97d7f42f1d7e59f6fcf4e05573dc25922fb4ffe90a14766ff9c3ba7fbffff⟩
def support599 : ℕ := 0x5b40c3dabffebe7354b6e751c7b6bb2635557b68537bea767a997bd1dffef2ea65e6da57573fee8229f1578f6fbb8c999f5bf73fdef9eb6ddf710b6fef76f05bf3bfaf047bfff9f9771bde

theorem row599_0 : rowOK 16 599 support599 0 599=true := by decide +kernel
theorem column599_0 : columnOK 599 support599 gate599.mask 0 299=true := by decide +kernel

theorem safe599 : Honest 16 gate599 := by
  refine make (q:=599) (d:=299) (image:=support599) (mask:=gate599.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row599_0 (by omega) hi
  · intro i hi
    exact column_part column599_0 (by omega) hi

def gate691 : Meter := ⟨691,230,0x3eb5ed8a83fbd3740ef1717c9b5d74bdcdd7f867d1198ba439f3dfffff⟩
def support691 : ℕ := 0x39b06479943afbbf6c5f75795de75cacb98fcdeebfe9f5268bbdedf5a2e630befdbdf2d547b3eede2ed3fff657e859e78cfebebe56f73d087b324ef11ff0d9bdbfd6d9f11e35bf0ce355ace432b9bbf8b2ccddfff7b9f

theorem row691_0 : rowOK 16 691 support691 0 691=true := by decide +kernel
theorem column691_0 : columnOK 691 support691 gate691.mask 0 230=true := by decide +kernel

theorem safe691 : Honest 16 gate691 := by
  refine make (q:=691) (d:=230) (image:=support691) (mask:=gate691.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row691_0 (by omega) hi
  · intro i hi
    exact column_part column691_0 (by omega) hi

def gate967 : Meter := ⟨967,483,0x3bfbe7b98bdec9679b795fb3eda95b1ecb3f4a2acd90c785ffa5cf790eff75aad9a3e75bcbe3a2954fe9d7f4914bae9f2fdffd5ae416d6d4f5b45ffff⟩
def support967 : ℕ := 0x78dfd3d87ed573612fdf6d3983fefa8db6b8b3f45ee7527e7f77fddefd6f77b7fdacd47a5bed77f0ee3d4f6c93352ae9740aafbbad5ef16d35f17ff9a4cb19a9dede7fea670db7b7d9651fcd9dac2afddb027dbd4bf3ac9779a87db9f0fb4eeb73ff773fef7bd271c5ba37edff1cbbcc35cbecdbdd3ce76bf7

theorem row967_0 : rowOK 16 967 support967 0 967=true := by decide +kernel
theorem column967_0 : columnOK 967 support967 gate967.mask 0 483=true := by decide +kernel

theorem safe967 : Honest 16 gate967 := by
  refine make (q:=967) (d:=483) (image:=support967) (mask:=gate967.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row967_0 (by omega) hi
  · intro i hi
    exact column_part column967_0 (by omega) hi

def gate829 : Meter := ⟨829,828,0x2f26bfe9572ebba29eda8f773c8e6e623a77ad3e994fea7d7c76b8fda11b42cb27495b77e79dddfbaf5e0b2e3a7a9af3dad47e7f6fbf2fc37d6f4f393210f5a7dffb6df9edffe7ecf4f7edfade73bef7265bb8fdd3fcdc29e199f2e7b3dd5f4e602047ba1fdffff⟩
def support829 : ℕ := 0x1e2e27cd053f357c4f7655f7ddd578e1f97c5cfcb73dfb4937f0397efce9ff55b8bff00b89cfef83bcd6575d3dc72373d5e986bb7b43fa663eceafc3cdbeb07bf7d7b34f79f4e73f736fb7fb8d59b64e7e37db73c7bad757f7a4eee92232777545f7b87df8737fff

theorem row829_0 : rowOK 16 829 support829 0 829=true := by decide +kernel
theorem column829_0 : columnOK 829 support829 gate829.mask 0 828=true := by decide +kernel

theorem safe829 : Honest 16 gate829 := by
  refine make (q:=829) (d:=828) (image:=support829) (mask:=gate829.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row829_0 (by omega) hi
  · intro i hi
    exact column_part column829_0 (by omega) hi

def gate1289 : Meter := ⟨1289,161,0x3db3ebef8d921b9fa2559baaab8a9df7b07bffff⟩
def support1289 : ℕ := 0xfff7af9f165dfbe8cdfef5cbac83b1fdbbbe3b3abfc9bf6deb4dfbbd19ec8355f7aac77ae5f7f9e257df69bbbe77b69da8f72c4bb7df751bbd6bf1c3c7dafb0f73eff395ab68f55b8f29fe8d40dfb42cdc9bdfac7d252b4ffa8e953d2dc7dfe2478fbbed4a85777e83543bf8ff6e535678ebd6dfbaaeb6597befff36eb66a6674d8d86bcfcdecb9097f66cbfdfd425afcffff21b9e75bf3ffd996aef3feaff4b5f

theorem row1289_0 : rowOK 16 1289 support1289 0 1024=true := by decide +kernel
theorem row1289_1024 : rowOK 16 1289 support1289 1024 265=true := by decide +kernel
theorem column1289_0 : columnOK 1289 support1289 gate1289.mask 0 161=true := by decide +kernel

theorem safe1289 : Honest 16 gate1289 := by
  refine make (q:=1289) (d:=161) (image:=support1289) (mask:=gate1289.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    by_cases cut0 : i < 1024
    · exact row_part row1289_0 (by omega) cut0
    exact row_part row1289_1024 (by omega) hi
  · intro i hi
    exact column_part column1289_0 (by omega) hi

def gate1013 : Meter := ⟨1013,92,0xb93de2e5ef79efd8283ffff⟩
def support1013 : ℕ := 0xbbb65ea0b8fc2ede9ed9325db2ca0be7fd7df3fc66bbb53ed9e1bb213a36a3cbfb7abf2a7cb57e2debec6eddf9bf0d6fb6151f8fbabbc553bf8e75dbde4ab5aad992df774b6b4e1fe6ebfbd176cee75fff873f93fdd279575ff49dfd9b7cbb7518d2932a6c954efc3739b32746e994c6efb279bf32e7de11df6bffddf6b7e

theorem row1013_0 : rowOK 16 1013 support1013 0 1013=true := by decide +kernel
theorem column1013_0 : columnOK 1013 support1013 gate1013.mask 0 92=true := by decide +kernel

theorem safe1013 : Honest 16 gate1013 := by
  refine make (q:=1013) (d:=92) (image:=support1013) (mask:=gate1013.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    exact row_part row1013_0 (by omega) hi
  · intro i hi
    exact column_part column1013_0 (by omega) hi

def gate1151 : Meter := ⟨1151,575,0x7fcb79b26ffc85f9c6db37edc63ff7f2361eef1e6b51fa4fbfe3b8caf2f7a84e8d4f7dcb96dd527feeae776c95dba9dffe5c31cf76c1dc58ebe579db05fdb1365d5f64d761e5ffff⟩
def support1151 : ℕ := 0x389ffb6f5929d6d1edbe95f485f5e7e9efb9d6e7aeab75c4ef8f6ec1959febbfbeab3defd7f9e1bcef46ac25e8eafffcacaeeafc94fee8f3e9dffb926e27a40ebc59dfca6027761defebb5df948771fd282ceda8fd73aa29cc7fb4cfe793ff71a7047fb7edf53f1c254cff7df30044ebef9fb90d8c2b3d7476f4ef8a4e31dbcfedf6f5f5eef3a9ef7ff773bf75cf4f9f

theorem row1151_0 : rowOK 16 1151 support1151 0 1024=true := by decide +kernel
theorem row1151_1024 : rowOK 16 1151 support1151 1024 127=true := by decide +kernel
theorem column1151_0 : columnOK 1151 support1151 gate1151.mask 0 575=true := by decide +kernel

theorem safe1151 : Honest 16 gate1151 := by
  refine make (q:=1151) (d:=575) (image:=support1151) (mask:=gate1151.mask) (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_
  · intro i hi
    by_cases cut0 : i < 1024
    · exact row_part row1151_0 (by omega) cut0
    exact row_part row1151_1024 (by omega) hi
  · intro i hi
    exact column_part column1151_0 (by omega) hi


end Window.Exponents
