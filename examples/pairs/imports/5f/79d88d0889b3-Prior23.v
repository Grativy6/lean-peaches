(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 93 93 90 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 155 150 true 84 10104683681720323346006080))) (fork
    (finish (stop 150 146 true 81 1531988776446024191311904))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 150 150 true 81 1813565784163946896293904))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 149 146 true 80 1125477054866410929389616))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 151 150 true 81 1634371084835860055441416))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 150 148 true 80 72))) (fork
    (finish (stop 150 147 true 80 958254581438554170196008))
    (finish (stop 77 75 false 80 0)))) (fork (fork
    (finish (stop 150 146 true 80 986632286867140863066136))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 152 151 true 81 1818060367358610706006072))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 77 77 false 80 0)) (fork (fork (fork
    (finish (stop 163 166 true 86 39046739689655071773032516))
    (finish (stop 156 162 true 82 2882692863123345960710724)))
    (finish (stop 80 84 false 80 0)))
    (finish (stop 79 80 false 80 0)))) (fork
    (finish (stop 151 149 true 80 1051792500255083812880420))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 150 152 true 80 1059991632654745835929620))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 151 149 true 80 915794590319615837995060))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 164 165 true 87 77508434981612446863458316))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 149 true 80 76))) (fork
    (finish (stop 153 150 true 81 1287636239671449817710636))
    (finish (stop 78 77 false 80 0)))) (fork (fork
    (finish (stop 155 150 true 82 2641926234676861985619996))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 151 147 true 80 1163731296634040773247036))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 75 73 false 80 0))
    (finish (stop 149 146 true 80 1179411029096693892120642))) (fork
    (finish (stop 152 149 true 81 1381918012619764065632290))
    (finish (stop 77 74 false 80 0)))) (fork (fork (fork
    (finish (stop 152 153 true 81 1249610982446824245166098))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 155 153 true 82 3096072071789848140185650))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 155 159 true 81 1235690941309866664480778))
    (finish (stop 81 83 false 80 0)))
    (finish (stop 154 157 true 80 74))) (fork
    (finish (stop 157 158 true 81 1550394617683051481661482)) (fork (fork
    (finish (stop 84 88 false 80 0))
    (finish (stop 158 164 true 81 1318362943793362595617130)))
    (finish (stop 83 86 false 80 0))))) (fork (fork (fork
    (finish (stop 162 165 true 85 19597829020540441431375898))
    (finish (stop 80 80 false 80 0)))
    (finish (stop 80 79 false 80 0))) (fork
    (finish (stop 155 155 true 81 1554873752129968892018746))
    (finish (stop 80 79 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 78 80 false 80 0)) (fork
    (finish (stop 80 82 false 80 0))
    (finish (stop 156 159 true 82 2485604823873570831275910))))
    (finish (stop 156 155 true 82 3147457260832618534928454))) (fork
    (finish (stop 154 153 true 81 1786929950972668043853862))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 151 153 true 80 1173384554093878242705430))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 151 true 80 1098181512144054260858934))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 159 160 true 84 10451631199587474766299150))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 160 158 true 84 10304470968896149084176430))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 154 151 true 81 1389464248373404730654750))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 152 true 82 2964391772645124944691262))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 75 73 false 80 0))
    (finish (stop 151 148 true 81 1849987069664183512465473))) (fork
    (finish (stop 154 151 true 82 3254582024257106310332449))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 154 155 true 82 2819755902585951936839697))
    (finish (stop 78 76 false 80 0)))
    (finish (stop 78 75 false 80 0))) (fork
    (finish (stop 151 149 true 80 1186755193124235035803697))
    (finish (stop 78 75 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 156 true 81 1887954802113214315905033))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 150 true 80 73))) (fork
    (finish (stop 154 153 true 81 1601797696422120582545449))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 156 true 81 1877136385968365761462297))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 148 true 80 1033049949929863882211385))
    (finish (stop 79 77 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 79 80 false 80 0))
    (finish (stop 157 158 true 82 2900713612102679572512837))) (fork (fork (fork
    (finish (stop 159 164 true 82 2802547570281336465784869))
    (finish (stop 160 164 true 82 2641562377315246455826213)))
    (finish (stop 83 86 false 80 0)))
    (finish (stop 82 83 false 80 0)))) (fork (fork (fork
    (finish (stop 173 176 true 90 619603632146805693008052245))
    (finish (stop 81 82 false 80 0)))
    (finish (stop 81 81 false 80 0))) (fork
    (finish (stop 154 154 true 80 1173437130291776495550517))
    (finish (stop 81 81 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 159 166 true 81 1885572024207207803842573)) (fork (fork (fork (fork (fork (fork
    (finish (stop 91 102 false 80 0))
    (finish (stop 160 178 true 81 1724693336747585671520397)))
    (finish (stop 90 100 false 80 0)))
    (finish (stop 89 99 false 80 0)))
    (finish (stop 88 96 false 80 0)))
    (finish (stop 87 95 false 80 0)))
    (finish (stop 86 93 false 80 0))))
    (finish (stop 157 162 true 80 77))) (fork
    (finish (stop 156 156 true 80 967991535391927487692845))
    (finish (stop 83 85 false 80 0)))) (fork (fork (fork
    (finish (stop 156 155 true 81 1292032374561740014223389))
    (finish (stop 82 83 false 80 0)))
    (finish (stop 82 82 false 80 0))) (fork
    (finish (stop 157 159 true 81 1404784124817240338989117))
    (finish (stop 82 82 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 78 77 false 80 0))
    (finish (stop 152 151 true 80 1106214348612214391308355))) (fork (fork
    (finish (stop 154 155 true 80 1185209329491718216613923))
    (finish (stop 155 158 true 80 906661715980524478895267)))
    (finish (stop 81 81 false 80 0)))) (fork (fork (fork
    (finish (stop 154 155 true 81 2020639665749263382478867))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 155 true 81 1986861370259153100996659))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 154 true 81 1693679992350815854985227))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 75))) (fork
    (finish (stop 153 151 true 80 1180742306938818469560363))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 158 159 true 83 5462935499318624448938011))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 163 162 true 85 19413630164333037763952699))
    (finish (stop 80 78 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 154 155 true 81 1590426727711159680884743))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 153 true 80 71))) (fork
    (finish (stop 155 154 true 81 2038813823879709689118759))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 156 157 true 82 3234236392354759443480599))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 157 155 true 82 3051859315513627997372471))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 154 true 81 1642351651118852423548943))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 79))) (fork
    (finish (stop 155 153 true 81 1708028412255495492993071))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 158 154 true 83 4972423752381266783109151))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 153 150 true 80 1085553995249659693498431))
    (finish (stop 80 78 false 80 0))))))))).

Theorem result : confirms 862346668373792835760198 0 data=true.
Proof. vm_compute;reflexivity. Qed.
