(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 92 92 86 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 149 145 true 81 1764984472972529898618944))) (fork
    (finish (stop 152 149 true 82 3270041848466737043865632))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 150 150 true 81 1331338530987072821395472))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 149 146 true 80 1009462202766322833555504))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 159 158 true 85 19601153902661571325609992))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 154 153 true 82 2757862025995872804798536))) (fork
    (finish (stop 152 151 true 81 1362161110692548403265576))
    (finish (stop 77 75 false 80 0)))) (fork (fork
    (finish (stop 150 146 true 80 1048983850351202242920472))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 150 146 true 80 1116818920611588169793592))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 77 77 false 80 0)) (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 151 166 true 80 878641478660878080409668))
    (finish (stop 162 176 true 85 19666550476853989304746052)))
    (finish (stop 85 99 false 80 0)))
    (finish (stop 84 97 false 80 0)))
    (finish (stop 83 91 false 80 0)))
    (finish (stop 82 89 false 80 0)))
    (finish (stop 81 86 false 80 0)))
    (finish (stop 80 84 false 80 0)))
    (finish (stop 79 80 false 80 0)))) (fork
    (finish (stop 153 151 true 81 1387688785238910537039908))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 152 154 true 81 1943444457579925557215252))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 151 149 true 80 1089561910687643283226676))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 158 159 true 84 10420558469377662214946828))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 153 151 true 81 1511157274518286468382796))) (fork
    (finish (stop 153 150 true 81 1602109228070900588347436))
    (finish (stop 78 77 false 80 0)))) (fork (fork
    (finish (stop 153 149 true 81 1244421850598434100215836))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 161 158 true 85 20036871859607388674850876))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 76 75 false 80 0))
    (finish (stop 152 150 true 81 1807485771318356705542210))) (fork
    (finish (stop 151 149 true 80 910019544456224596557858))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 154 158 true 81 1898443689750486853877778))
    (finish (stop 80 80 false 80 0)))
    (finish (stop 80 79 false 80 0))) (fork
    (finish (stop 156 157 true 81 1694352137612275530858546)) (fork (fork
    (finish (stop 83 87 false 80 0))
    (finish (stop 157 161 true 81 1665236678980426896346482)))
    (finish (stop 82 86 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 159 160 true 84 10517194711299546622693386))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 154 155 true 81 1284483683340543498125386))) (fork
    (finish (stop 158 157 true 83 5404515520754746367410218))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 150 true 81 1787512299324858395787290))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 154 true 81 2042354328550845144105018))
    (finish (stop 79 77 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 161 161 true 85 19534589324510676817919494))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 154 154 true 81 1879501860182118795051078))) (fork
    (finish (stop 152 151 true 80 1023765086011977826828326))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 151 153 true 80 982210260263577388580886))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 151 true 80 863824707944423186497590))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 153 true 81 1403149915241221167513614))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 156 153 true 82 2637927200247724782911534))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 159 160 true 84 10426445985641364365246494))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 152 true 82 3008442597493143353950270))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 76 74 false 80 0))
    (finish (stop 152 149 true 81 2019992263047490740158529))) (fork
    (finish (stop 155 153 true 82 3021743159211280973168673))
    (finish (stop 78 76 false 80 0)))) (fork (fork (fork
    (finish (stop 153 156 true 81 1293790778007739737047057))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 153 true 81 2034178007398556989653041))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 155 159 true 81 1320447749748165538759689))
    (finish (stop 81 85 false 80 0)))
    (finish (stop 156 157 true 81 1907836059079336666333257))) (fork
    (finish (stop 160 159 true 83 5678782507733058955771945))
    (finish (stop 81 83 false 80 0)))) (fork (fork (fork
    (finish (stop 160 165 true 82 3252267793395019639947289)) (fork (fork (fork (fork (fork (fork
    (finish (stop 90 102 false 80 0))
    (finish (stop 159 177 true 81 1724693336747585671520409)))
    (finish (stop 89 101 false 80 0)))
    (finish (stop 88 94 false 80 0)))
    (finish (stop 87 93 false 80 0)))
    (finish (stop 86 91 false 80 0)))
    (finish (stop 85 90 false 80 0))))
    (finish (stop 83 85 false 80 0))) (fork
    (finish (stop 155 157 true 80 1057580084322631461896249))
    (finish (stop 82 83 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 156 157 true 82 2800985543936936221119749))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 165 167 true 86 38728127526013960397520965))) (fork
    (finish (stop 155 154 true 81 1270716127398116223615013))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 152 154 true 80 971874867897777474502677))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 154 true 81 1293671026580379309965365))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 155 true 81 1442300865877014211985421))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 153 true 80 77))) (fork
    (finish (stop 153 152 true 80 1077194740132307563184173))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 158 160 true 83 5531876156677891364487197))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 152 true 81 1743586249847026818744381))
    (finish (stop 80 78 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 78 77 false 80 0))
    (finish (stop 160 158 true 84 10154268529790454620749891))) (fork (fork (fork (fork
    (finish (stop 154 159 true 80 1173352180448209496178723))
    (finish (stop 157 163 true 81 1466847105835809984347683)))
    (finish (stop 83 89 false 80 0)))
    (finish (stop 82 83 false 80 0)))
    (finish (stop 81 81 false 80 0)))) (fork (fork (fork
    (finish (stop 154 155 true 81 1897636662297370787053587))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 159 158 true 83 5223170616514525398040627))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 153 true 80 916307867958559140814859))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 157 157 true 82 2568967366681086996250699))) (fork
    (finish (stop 155 155 true 81 2068193614811874262515755))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 153 150 true 80 951410942567889485430811))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 155 true 81 1263943233814467912400955))
    (finish (stop 80 78 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 154 155 true 81 1676277460912452045054983))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 153 true 80 1076699558094279108722759))) (fork
    (finish (stop 159 158 true 83 5294870225707280164192295))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 158 158 true 83 5047062547900293013569559))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 157 155 true 82 2562168588568420419633207))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 154 true 81 1269017264387857364025359))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 79))) (fork
    (finish (stop 153 151 true 80 1003235336770336036225071))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 157 153 true 82 2805868050124450754986015))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 157 153 true 82 2846996693360037358207039))
    (finish (stop 80 78 false 80 0))))))))).

Theorem result : confirms 862346668373792835760204 0 data=true.
Proof. vm_compute;reflexivity. Qed.
