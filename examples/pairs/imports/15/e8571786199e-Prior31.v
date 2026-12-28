(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 94 94 87 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 147 143 true 80 971626903850429502718016))) (fork
    (finish (stop 154 150 true 83 5246533010871337099460640))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 150 150 true 81 1331978341830621164208144))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 153 150 true 82 3013462147508223923454000))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 154 true 82 2934525492332686561536008))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 152 152 true 81 1700051933833072276930632))) (fork
    (finish (stop 152 151 true 81 1622419174624730888011816))
    (finish (stop 77 75 false 80 0)))) (fork (fork
    (finish (stop 150 146 true 80 946829661220719197945880))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 154 152 true 82 3058753786111176942288952))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 77 77 false 80 0)) (fork
    (finish (stop 153 154 true 81 1732518203402801087774788))
    (finish (stop 162 162 true 85 20168894113432066330904516)))) (fork
    (finish (stop 157 155 true 83 5093409353491835334426660))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 150 152 true 80 1206932938706720391168020))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 163 159 true 86 38797999973512688168861748))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 156 158 true 83 5212467505390608194060300))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 149 true 80 906694364710971881029708))) (fork
    (finish (stop 153 150 true 81 1802667283523477673345068))
    (finish (stop 78 77 false 80 0)))) (fork (fork
    (finish (stop 153 149 true 81 1539161858870766450245660))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 153 149 true 81 1574079118553709748944956))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 75 73 false 80 0))
    (finish (stop 153 149 true 82 2586676240991848165802050))) (fork
    (finish (stop 150 148 true 80 937165917219442929958946))
    (finish (stop 77 74 false 80 0)))) (fork (fork (fork
    (finish (stop 150 152 true 80 1085643043574475609079826))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 153 150 true 81 1733882307701134592049202))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 82 88 false 80 0)) (fork (fork (fork
    (finish (stop 89 98 false 80 0)) (fork
    (finish (stop 160 176 true 80 1195451595603926010950794))
    (finish (stop 164 180 true 82 2669124456262878841588874))))
    (finish (stop 87 95 false 80 0)))
    (finish (stop 85 91 false 80 0))))
    (finish (stop 157 159 true 81 1355319180583588176330826))) (fork
    (finish (stop 156 157 true 81 1869736965074222573420586))
    (finish (stop 81 81 false 80 0)))) (fork (fork (fork
    (finish (stop 154 158 true 81 1930107087111848321875994))
    (finish (stop 80 80 false 80 0)))
    (finish (stop 80 79 false 80 0))) (fork
    (finish (stop 155 155 true 81 2066084911880167875412026))
    (finish (stop 80 79 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 78 80 false 80 0)) (fork (fork
    (finish (stop 81 83 false 80 0))
    (finish (stop 154 160 true 81 1801252260571802428006022)))
    (finish (stop 80 82 false 80 0))))
    (finish (stop 156 155 true 82 2991619166897920242876486))) (fork
    (finish (stop 154 153 true 81 1369952406726694167117862))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 157 157 true 83 5407582232712936173862934))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 151 true 80 1072017687979258779009078))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 155 155 true 82 3252343017434579385679886))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 154 153 true 81 1813388729421943762059342))) (fork
    (finish (stop 152 150 true 80 897425312944571662991406))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 154 151 true 81 1588762841712627277627422))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 151 true 81 1617078478989526713761854))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 75 73 false 80 0))
    (finish (stop 155 152 true 83 5183977806570153033334849))) (fork
    (finish (stop 154 151 true 82 2722763440093697975255073))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 164 164 true 87 77420548588201688967413777))
    (finish (stop 78 76 false 80 0)))
    (finish (stop 78 75 false 80 0))) (fork
    (finish (stop 153 152 true 81 2052621328736549739692081))
    (finish (stop 78 75 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 157 159 true 83 5511886288370425000286217))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 156 155 true 82 2833419889721787128217673))) (fork
    (finish (stop 154 153 true 81 1684837144147079307722793))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 155 157 true 82 2815390519498968058036249))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 148 true 80 892271316688340225359929))
    (finish (stop 79 77 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 79 80 false 80 0))
    (finish (stop 155 155 true 81 1210106411235346586009669))) (fork (fork (fork
    (finish (stop 159 164 true 82 2818050896839769092784165))
    (finish (stop 164 167 true 84 9978510553953785160100645)))
    (finish (stop 83 86 false 80 0)))
    (finish (stop 82 83 false 80 0)))) (fork (fork (fork
    (finish (stop 155 158 true 81 1224412676869863189250069))
    (finish (stop 81 82 false 80 0)))
    (finish (stop 81 81 false 80 0))) (fork
    (finish (stop 154 154 true 80 1188749585197618295734325))
    (finish (stop 81 81 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 157 true 80 894782562132465014091789))
    (finish (stop 82 85 false 80 0)))
    (finish (stop 161 163 true 83 5364608324539916962758733))) (fork
    (finish (stop 155 155 true 80 1005946574220310368747565))
    (finish (stop 82 83 false 80 0)))) (fork (fork (fork
    (finish (stop 167 173 true 85 19956579267055541800665117)) (fork (fork (fork (fork (fork (fork
    (finish (stop 91 100 false 80 0))
    (finish (stop 160 178 true 81 1724693336747585671520413)))
    (finish (stop 90 98 false 80 0)))
    (finish (stop 89 97 false 80 0)))
    (finish (stop 88 94 false 80 0)))
    (finish (stop 87 93 false 80 0)))
    (finish (stop 86 91 false 80 0))))
    (finish (stop 84 85 false 80 0))) (fork
    (finish (stop 156 155 true 80 1036958353830481093460029))
    (finish (stop 83 84 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 78 77 false 80 0))
    (finish (stop 152 151 true 80 1044823584334909003530307))) (fork
    (finish (stop 156 156 true 81 1583130002812109970210851)) (fork (fork (fork (fork (fork
    (finish (stop 86 91 false 80 0))
    (finish (stop 167 179 true 86 39514795204905303296673891)))
    (finish (stop 85 90 false 80 0)))
    (finish (stop 84 88 false 80 0)))
    (finish (stop 83 87 false 80 0)))
    (finish (stop 82 82 false 80 0))))) (fork (fork (fork
    (finish (stop 156 158 true 82 2922341712450373961121811))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 155 true 81 1559270886662148349493299))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 153 true 80 1143183079717621050761227))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 1057810092162800527867979))) (fork
    (finish (stop 153 151 true 80 1166851936587706615726123))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 153 150 true 80 904970018555517581918235))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 157 156 true 82 3031196656308064085868603))
    (finish (stop 80 78 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 152 154 true 80 1042053421807321958306823))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 155 155 true 81 1303373149272022078980167))) (fork
    (finish (stop 155 154 true 81 1989429447451298347614247))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 156 157 true 82 3264292247795616089899031))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 154 true 81 1388637459145221447090231))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 162 162 true 85 19889792922620446445142031))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 79))) (fork
    (finish (stop 157 154 true 82 3209123870587100365586479))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 155 152 true 81 1258698113627867838414879))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 161 159 true 84 9817209622075633693622335))
    (finish (stop 80 78 false 80 0))))))))).

Theorem result : confirms 862346668373792835760206 0 data=true.
Proof. vm_compute;reflexivity. Qed.
