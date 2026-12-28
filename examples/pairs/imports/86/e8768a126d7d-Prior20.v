(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 92 92 86 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 147 143 true 80 1094408432405040278274112))) (fork
    (finish (stop 148 145 true 80 948169861135213738852384))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 148 149 true 80 1042207254558631669006352))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 149 146 true 80 1089549786997446401851440))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 149 149 true 80 1120186421330182602833928))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 150 148 true 80 72))) (fork
    (finish (stop 154 152 true 82 2827998330319200214581288))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 151 147 true 81 1374594403192223790268440))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 150 146 true 80 1014326504695048687321144))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 160 161 true 85 19501588165031843036937220))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 150 true 80 68))) (fork
    (finish (stop 161 158 true 85 19846251668177967393013796))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 156 158 true 83 5647223654832691036028948))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 155 152 true 82 2803614851215067071905844))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 154 true 82 3273537726080287201034252))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 149 true 80 76))) (fork
    (finish (stop 153 150 true 81 1458420844583618246344748))
    (finish (stop 78 77 false 80 0)))) (fork (fork
    (finish (stop 155 150 true 82 2489593335186960462905372))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 153 149 true 81 1609515313919305797599292))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 75 73 false 80 0))
    (finish (stop 153 149 true 82 2520563110231673132810306))) (fork
    (finish (stop 152 149 true 81 1290385967553728768639010))
    (finish (stop 77 74 false 80 0)))) (fork (fork (fork
    (finish (stop 150 152 true 80 1118857050884863799853074))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 153 150 true 81 1807557702811605067104306))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 157 160 true 82 2511409365315637006282762))
    (finish (stop 81 83 false 80 0)))
    (finish (stop 154 157 true 80 74))) (fork
    (finish (stop 157 158 true 81 1988970611977945377407018)) (fork
    (finish (stop 83 86 false 80 0))
    (finish (stop 156 160 true 80 1149000921072525685788906))))) (fork (fork (fork
    (finish (stop 154 158 true 81 1222480539259094553329690))
    (finish (stop 80 80 false 80 0)))
    (finish (stop 80 79 false 80 0))) (fork
    (finish (stop 155 155 true 81 1477881654052323650961466))
    (finish (stop 80 79 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 153 154 true 81 1793033132475061516888070))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 152 true 80 70))) (fork
    (finish (stop 156 154 true 82 2868322015161463726932006))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 155 156 true 82 2789014938300267003641878))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 158 157 true 83 5022365305279631348203574))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 153 true 81 1801255557361538497511438))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 152 150 true 80 1130841276619973231378478))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 156 152 true 82 2635665685241483684216862))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 152 true 82 3131076552095164453093438))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 74 71 false 80 0))
    (finish (stop 154 150 true 83 5514543460371028198293569))) (fork
    (finish (stop 151 147 true 81 1732399841898836134985761))
    (finish (stop 76 72 false 80 0)))) (fork (fork (fork
    (finish (stop 161 162 true 86 39432733372714378277683217))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 150 147 true 80 958180578500583450738737))
    (finish (stop 77 74 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 151 true 81 1916714314763815133921289))
    (finish (stop 78 78 false 80 0)))
    (finish (stop 151 149 true 80 73))) (fork
    (finish (stop 153 152 true 81 1446014015541070134247465))
    (finish (stop 78 76 false 80 0)))) (fork (fork
    (finish (stop 151 147 true 80 1005123063970672473538585))
    (finish (stop 78 75 false 80 0))) (fork
    (finish (stop 151 147 true 80 1036222789910541925089337))
    (finish (stop 78 75 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 153 155 true 81 1579271004114124191732741))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 69))) (fork
    (finish (stop 152 150 true 80 1089137468865994960142373))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 155 true 81 1224374793666118289457173))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 152 true 81 1750264835892838131564597))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 151 152 true 80 923866704326033499488269))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 150 true 80 77))) (fork
    (finish (stop 152 149 true 80 899927281806582831120429))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 154 150 true 81 2065569737563790871887901))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 150 true 81 1824825710747643684061245))
    (finish (stop 79 77 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 76 74 false 80 0))
    (finish (stop 150 147 true 80 981071636816168793145411))) (fork
    (finish (stop 151 149 true 80 1150314683087020315639843))
    (finish (stop 78 75 false 80 0)))) (fork (fork (fork
    (finish (stop 153 154 true 81 1733380763471995247525907))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 151 true 81 1860930510513919156551731))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 156 158 true 82 2437949236470008975540235))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 75))) (fork
    (finish (stop 153 151 true 80 999887057869905124655147))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 156 158 true 82 2789035395143244573573147))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 153 150 true 80 881177905971013143756859))
    (finish (stop 80 78 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 83 88 false 80 0)) (fork (fork (fork (fork (fork (fork
    (finish (stop 90 100 false 80 0))
    (finish (stop 159 177 true 81 1724693336747585671520391)))
    (finish (stop 89 99 false 80 0)))
    (finish (stop 88 97 false 80 0)))
    (finish (stop 87 96 false 80 0)))
    (finish (stop 86 91 false 80 0)))
    (finish (stop 85 90 false 80 0))))
    (finish (stop 159 163 true 81 1964504456873772408897607))) (fork
    (finish (stop 157 159 true 80 992985582774707560644647))
    (finish (stop 84 86 false 80 0)))) (fork (fork (fork (fork (fork
    (finish (stop 161 173 true 81 1661999935119938777514007))
    (finish (stop 162 173 true 81 1338244111998129317283351)))
    (finish (stop 88 98 false 80 0)))
    (finish (stop 87 96 false 80 0)))
    (finish (stop 86 88 false 80 0))) (fork
    (finish (stop 160 163 true 81 1424804732845527803101239))
    (finish (stop 85 87 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 160 165 true 82 2562089196093509794824207))
    (finish (stop 84 88 false 80 0)))
    (finish (stop 157 159 true 80 79))) (fork
    (finish (stop 161 163 true 82 2520188911345921987444783))
    (finish (stop 84 86 false 80 0)))) (fork (fork (fork
    (finish (stop 163 169 true 83 5206036825227585627619359))
    (finish (stop 85 88 false 80 0)))
    (finish (stop 85 87 false 80 0))) (fork
    (finish (stop 161 165 true 81 1346513166131401079128127)) (fork
    (finish (stop 87 92 false 80 0))
    (finish (stop 160 166 true 80 1208925819614629174706175)))))))))).

Theorem result : confirms 862346668373792835760195 0 data=true.
Proof. vm_compute;reflexivity. Qed.
