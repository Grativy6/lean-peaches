(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 93 93 86 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 151 146 true 82 2493409502955172672831552))) (fork
    (finish (stop 150 146 true 81 1550066810282091562926112))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 148 149 true 80 1200761212008508104376336))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 153 150 true 82 2630445334157977158942768))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 151 150 true 81 1279964514480471087044616))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 150 148 true 80 72))) (fork
    (finish (stop 154 152 true 82 2629325649825550724759592))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 153 154 true 82 2801357767339583572279320))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 150 146 true 80 909121840938921597337656))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 77 77 false 80 0)) (fork (fork (fork
    (finish (stop 155 159 true 82 3277322339111533778305092))
    (finish (stop 160 165 true 84 10039640944194026083833412)))
    (finish (stop 80 84 false 80 0)))
    (finish (stop 79 80 false 80 0)))) (fork
    (finish (stop 155 152 true 82 2602181419552823211720740))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 160 161 true 85 20117625968248578654601236))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 159 156 true 84 10268070511192036459151412))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 154 true 82 3257759019077805335494668))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 149 true 80 76))) (fork
    (finish (stop 153 150 true 81 1480902801327446554574892))
    (finish (stop 78 77 false 80 0)))) (fork (fork
    (finish (stop 153 149 true 81 1889400738229142761242652))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 153 149 true 81 2069194341178092541706300))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 76 75 false 80 0))
    (finish (stop 154 153 true 82 2795640957858829966508098))) (fork
    (finish (stop 153 150 true 81 1605147254374944798146594))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 158 163 true 82 2432929923098022873006098)) (fork
    (finish (stop 83 89 false 80 0))
    (finish (stop 161 166 true 83 5325222329472195255665042))))
    (finish (stop 81 80 false 80 0))) (fork
    (finish (stop 157 156 true 82 2421414916527831463755826))
    (finish (stop 80 79 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 153 true 81 1278099680706421481181194))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 74))) (fork
    (finish (stop 156 155 true 82 2715734097644767288492074))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 155 157 true 82 2488543780680683917148186))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 155 true 82 3226205258361780003930170))
    (finish (stop 79 77 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 153 154 true 81 1826398372858760659998214))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 156 155 true 82 3022314549036572936765510))) (fork
    (finish (stop 152 151 true 80 996310660259606456959014))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 151 153 true 80 1117375892793582227030038))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 151 true 80 1061444533090885537103926))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 153 true 81 2063130138657146381533198))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 156 153 true 82 2670249434568271123709998))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 152 149 true 80 957820289599554138931230))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 152 true 82 2436741105160736930267198))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 74 71 false 80 0))
    (finish (stop 158 153 true 85 19418370977559981118718017))) (fork
    (finish (stop 151 147 true 81 1359886763540945710350369))
    (finish (stop 76 72 false 80 0)))) (fork (fork (fork
    (finish (stop 157 157 true 84 10426042126212238364639249))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 156 152 true 83 5314066312930181754388529))
    (finish (stop 77 74 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 151 true 81 1246763626170380819904521))
    (finish (stop 78 78 false 80 0)))
    (finish (stop 151 149 true 80 73))) (fork
    (finish (stop 155 153 true 82 2720191341325349073977385))
    (finish (stop 78 76 false 80 0)))) (fork (fork (fork
    (finish (stop 154 155 true 82 2721649370440352292405273))
    (finish (stop 78 76 false 80 0)))
    (finish (stop 78 75 false 80 0))) (fork
    (finish (stop 155 153 true 82 3107192053744976707715129))
    (finish (stop 78 75 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 78 78 false 80 0)) (fork
    (finish (stop 152 153 true 80 1095589024025757689577541))
    (finish (stop 165 168 true 86 38963905122395494702715333)))) (fork
    (finish (stop 152 150 true 80 1181858670767844374872101))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 155 true 81 1711530424021045601107989))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 152 true 81 1784145181702365749706805))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 151 152 true 80 1073058821957565385097229))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 150 true 80 77))) (fork
    (finish (stop 152 149 true 80 1008976360560602847903789))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 154 150 true 81 1588502021557205520613405))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 148 true 80 1020838205353068159041597))
    (finish (stop 79 77 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 77 76 false 80 0))
    (finish (stop 153 151 true 81 1888946593147858085478467))) (fork
    (finish (stop 156 154 true 82 2803863863481640499019811))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 154 155 true 81 1667834335778840756879379))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 157 156 true 82 2819855862795679748325427))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 156 160 true 81 2036320768372424555621387))
    (finish (stop 82 84 false 80 0)))
    (finish (stop 155 158 true 80 75))) (fork
    (finish (stop 157 158 true 81 1859133672668889014599723))
    (finish (stop 82 82 false 80 0)))) (fork (fork (fork
    (finish (stop 155 161 true 80 948117811309347300442139))
    (finish (stop 83 86 false 80 0)))
    (finish (stop 83 85 false 80 0))) (fork
    (finish (stop 157 160 true 80 1190704255522288147890235)) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 91 102 false 80 0))
    (finish (stop 160 176 true 81 1724693336747585671520379)))
    (finish (stop 90 96 false 80 0)))
    (finish (stop 89 95 false 80 0)))
    (finish (stop 88 93 false 80 0)))
    (finish (stop 87 92 false 80 0)))
    (finish (stop 86 89 false 80 0)))
    (finish (stop 85 88 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 81 84 false 80 0)) (fork
    (finish (stop 83 87 false 80 0))
    (finish (stop 155 161 true 80 1086921813037913930085255))))
    (finish (stop 165 165 true 85 19796160296189552735813703))) (fork
    (finish (stop 157 157 true 81 1836901787121799556759591))
    (finish (stop 82 82 false 80 0)))) (fork (fork (fork
    (finish (stop 156 159 true 81 1313193925261840655319063))
    (finish (stop 82 82 false 80 0)))
    (finish (stop 82 81 false 80 0))) (fork
    (finish (stop 157 157 true 81 1891099998316884542881847))
    (finish (stop 82 81 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 157 160 true 81 1212363461340719969304591))
    (finish (stop 83 87 false 80 0)))
    (finish (stop 156 157 true 80 79))) (fork
    (finish (stop 156 156 true 80 917697533565603107831855))
    (finish (stop 83 85 false 80 0)))) (fork (fork (fork
    (finish (stop 158 158 true 81 1306625379724660416970783))
    (finish (stop 84 86 false 80 0)))
    (finish (stop 84 85 false 80 0))) (fork
    (finish (stop 162 164 true 82 2796231253669188672159807)) (fork
    (finish (stop 86 88 false 80 0))
    (finish (stop 159 165 true 80 1208925819614629174706175)))))))))).

Theorem result : confirms 862346668373792835760189 0 data=true.
Proof. vm_compute;reflexivity. Qed.
