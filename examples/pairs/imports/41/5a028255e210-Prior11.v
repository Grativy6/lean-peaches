(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 93 93 85 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 149 145 true 81 1284483683340543498125376))) (fork
    (finish (stop 152 149 true 82 2691388989911634955730976))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 150 150 true 81 1686982630369831213334544))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 155 151 true 83 5082568015471636771766320))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 149 149 true 80 1036479318128357175822344))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 150 148 true 80 72))) (fork
    (finish (stop 154 152 true 82 2515531362419311969828904))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 155 155 true 83 5272313067387966002823192))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 154 152 true 82 2731795047237464298094648))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 77 78 false 80 0)) (fork (fork (fork (fork (fork (fork
    (finish (stop 84 92 false 80 0))
    (finish (stop 153 166 true 81 1604044469291746021105796)))
    (finish (stop 83 87 false 80 0)))
    (finish (stop 82 86 false 80 0)))
    (finish (stop 81 84 false 80 0)))
    (finish (stop 80 83 false 80 0)))
    (finish (stop 79 80 false 80 0))))
    (finish (stop 153 152 true 81 1360041547066457821544516))) (fork
    (finish (stop 153 151 true 81 1880208475422699330469924))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 158 159 true 84 10435247563229792152059924))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 151 149 true 80 1173540244708844770426932))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 154 true 82 2525514093451927360831500))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 149 true 80 76))) (fork
    (finish (stop 153 150 true 81 1271376554196457226240044))
    (finish (stop 78 77 false 80 0)))) (fork (fork
    (finish (stop 155 150 true 82 2511507125286682165772316))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 153 149 true 81 1912558425562206311546940))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 75 73 false 80 0))
    (finish (stop 155 152 true 83 5515724051991745609596994))) (fork
    (finish (stop 150 148 true 80 1036779442529999844802594))
    (finish (stop 77 74 false 80 0)))) (fork (fork (fork
    (finish (stop 152 153 true 81 1789469751258639594684434))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 153 150 true 81 1719558037129130053468210))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 158 161 true 83 5029127749408416117507082))
    (finish (stop 80 82 false 80 0)))
    (finish (stop 153 152 true 80 74))) (fork
    (finish (stop 159 158 true 83 5450858671114871522721834))
    (finish (stop 80 80 false 80 0)))) (fork (fork (fork
    (finish (stop 153 152 true 80 1074218266883562238115866))
    (finish (stop 81 81 false 80 0)))
    (finish (stop 81 80 false 80 0))) (fork (fork
    (finish (stop 155 159 true 80 883718332477617312104506))
    (finish (stop 156 160 true 80 1113746269329918675418298)))
    (finish (stop 82 84 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 153 154 true 81 1425840810576437406102790))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 152 true 80 906694364710971881029702))) (fork
    (finish (stop 156 154 true 82 2615937985086806638460966))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 151 153 true 80 1160416322456085694775318))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 151 true 80 1105854420929994941268022))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 155 155 true 82 2583883918299330481094670))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 154 152 true 81 1939536660980367104147502))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 157 153 true 83 5350173899403231806619678))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 151 true 81 1955059723908033118470206))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 75 73 false 80 0))
    (finish (stop 153 151 true 82 2493409502955172672831553))) (fork
    (finish (stop 154 151 true 82 2729872920431263880314913))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 150 151 true 80 1013663981564048398352401))
    (finish (stop 78 76 false 80 0)))
    (finish (stop 78 75 false 80 0))) (fork
    (finish (stop 155 153 true 82 2429901339787861654765617))
    (finish (stop 78 75 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 161 163 true 85 19666321768265414266607625))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 150 true 80 73))) (fork
    (finish (stop 154 153 true 81 1480262940702788078796841))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 159 160 true 84 10525770114915166073126937))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 148 true 80 1000691478520815811559481))
    (finish (stop 79 77 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 80 81 false 80 0))
    (finish (stop 160 160 true 83 5062376869636259669082181))) (fork (fork
    (finish (stop 158 162 true 81 1355972216724973567344677))
    (finish (stop 159 163 true 81 1231876258756354734704037)))
    (finish (stop 83 85 false 80 0)))) (fork (fork (fork
    (finish (stop 157 163 true 81 1998194747512877673873429))
    (finish (stop 83 85 false 80 0)))
    (finish (stop 83 84 false 80 0))) (fork
    (finish (stop 163 165 true 83 4906585984684655288254517)) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 91 101 false 80 0))
    (finish (stop 160 176 true 81 1724693336747585671520373)))
    (finish (stop 90 99 false 80 0)))
    (finish (stop 89 98 false 80 0)))
    (finish (stop 88 95 false 80 0)))
    (finish (stop 87 94 false 80 0)))
    (finish (stop 86 92 false 80 0)))
    (finish (stop 85 91 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 155 157 true 81 1218164013623146371776525))
    (finish (stop 81 84 false 80 0)))
    (finish (stop 154 154 true 80 77))) (fork
    (finish (stop 156 154 true 81 1757641328025141935865901))
    (finish (stop 81 82 false 80 0)))) (fork (fork
    (finish (stop 156 153 true 81 1641458188619671266131997))
    (finish (stop 81 81 false 80 0))) (fork
    (finish (stop 158 158 true 82 2968007334483572016807997))
    (finish (stop 81 81 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 79 80 false 80 0)) (fork (fork
    (finish (stop 159 163 true 83 5043487403704781088227395))
    (finish (stop 162 164 true 84 10434062187143503218024259)))
    (finish (stop 81 83 false 80 0)))) (fork
    (finish (stop 161 159 true 84 9929726257525808477241379))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 152 154 true 80 978694054273998756249619))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 153 152 true 80 1157589341505428419248179))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 154 true 81 1459924724216824710004747))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 75))) (fork
    (finish (stop 155 155 true 81 1388925297567468089245739))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 156 158 true 82 3270538424258851762077723))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 155 true 81 1513518457759721290989627))
    (finish (stop 80 78 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 154 155 true 81 1281005938792321781556231))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 153 true 80 71))) (fork
    (finish (stop 155 154 true 81 1549320761078833634869287))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 154 155 true 81 1378510415555921704910871))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 157 155 true 82 2597196937951761796169783))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 153 true 80 915839119304658867716111))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 79))) (fork
    (finish (stop 159 158 true 83 5615709059542348990513199))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 153 150 true 80 1008287978586010749501471))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 152 true 81 1851167661284900923768895))
    (finish (stop 80 78 false 80 0))))))))).

Theorem result : confirms 862346668373792835760186 0 data=true.
Proof. vm_compute;reflexivity. Qed.
