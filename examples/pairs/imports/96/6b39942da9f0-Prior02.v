(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 91 91 88 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 153 149 true 83 5515724051991745609596992))) (fork
    (finish (stop 150 146 true 81 1390200097435861903212576))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 150 150 true 81 1902067031634387139559440))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 153 150 true 82 2923470035307404673941552))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 151 150 true 81 1963181795530574177792008))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 150 148 true 80 72))) (fork
    (finish (stop 152 151 true 81 1775019516438103241785384))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 151 147 true 81 1995076190109652563787800))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 152 151 true 81 1998446465969397983871032))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 150 152 true 80 1015751196607371186421508))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 155 153 true 82 2720083094132915643088964))) (fork
    (finish (stop 153 151 true 81 1812091190194173049307172))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 152 154 true 81 1908669875233949329915924))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 155 152 true 82 3106339468292319944376372))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 154 true 82 2586316280440945916313612))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 149 true 80 76))) (fork
    (finish (stop 153 150 true 81 1414488025586310989217836))
    (finish (stop 78 77 false 80 0)))) (fork (fork
    (finish (stop 155 150 true 82 3254704263359259507425308))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 155 150 true 82 2989257983656485420269628))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 78 79 false 80 0)) (fork (fork (fork (fork
    (finish (stop 156 164 true 82 3215931574834228390527042))
    (finish (stop 161 167 true 84 9978823897745593223746626)))
    (finish (stop 82 90 false 80 0)))
    (finish (stop 81 84 false 80 0)))
    (finish (stop 80 82 false 80 0)))) (fork
    (finish (stop 156 155 true 82 3172473544470552790433826))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 159 160 true 84 9887642195939516632530962))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 160 158 true 84 10120626280286026825990194))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 151 152 true 80 980454105591487441256458))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 74))) (fork
    (finish (stop 154 154 true 81 1862457864317401586204714))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 150 true 81 1389419802853012303511578))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 154 true 81 1377750421377218991095866))
    (finish (stop 79 77 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 153 154 true 81 1840290523059102114432006))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 152 true 80 70))) (fork
    (finish (stop 154 153 true 81 2000639221010315102650406))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 154 true 81 1785698181431603266322454))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 154 true 82 3084074248195352515575862))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 153 true 81 1348719036194900760330254))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 152 150 true 80 1043171460203706367082542))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 152 149 true 80 1146415183873756381577246))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 151 true 81 1492267808586807887527998))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 74 71 false 80 0))
    (finish (stop 152 147 true 82 3097872412762487260184641))) (fork
    (finish (stop 149 146 true 80 875922719970965059534881))
    (finish (stop 76 72 false 80 0)))) (fork (fork (fork
    (finish (stop 165 165 true 88 155600710531223754030186513))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 152 148 true 81 1999794830187033828261937))
    (finish (stop 77 74 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 151 true 81 1688385964137976572882953))
    (finish (stop 78 78 false 80 0)))
    (finish (stop 151 149 true 80 73))) (fork
    (finish (stop 153 152 true 81 1520703929836975478013993))
    (finish (stop 78 76 false 80 0)))) (fork (fork (fork
    (finish (stop 154 155 true 82 2598002123413867781423129))
    (finish (stop 78 76 false 80 0)))
    (finish (stop 78 75 false 80 0))) (fork
    (finish (stop 155 153 true 82 2670203098157605015519289))
    (finish (stop 78 75 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 151 153 true 80 1097566296314552343546117))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 906694364710971881029701))) (fork
    (finish (stop 156 153 true 82 2620805550720086475538469))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 163 163 true 86 38821915034436973195427861))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 160 157 true 84 9882824690745818568720437))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 157 159 true 83 4956143851902339220439053))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 150 true 80 77))) (fork
    (finish (stop 154 151 true 81 1664299342297779964739629))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 154 150 true 81 1252055492347117470482461))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 150 true 81 2016450488185338506248253))
    (finish (stop 79 77 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 79 80 false 80 0))
    (finish (stop 163 165 true 85 19871718159915467059232835))) (fork
    (finish (stop 157 158 true 81 1831078770326194580619299)) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 89 97 false 80 0))
    (finish (stop 158 172 true 81 1724693336747585671520355)))
    (finish (stop 88 95 false 80 0)))
    (finish (stop 87 94 false 80 0)))
    (finish (stop 86 91 false 80 0)))
    (finish (stop 85 90 false 80 0)))
    (finish (stop 84 88 false 80 0)))
    (finish (stop 83 87 false 80 0))))) (fork (fork (fork
    (finish (stop 155 159 true 81 1550773180489735071596563))
    (finish (stop 81 81 false 80 0)))
    (finish (stop 81 80 false 80 0))) (fork
    (finish (stop 162 160 true 84 10067654148835360634830899))
    (finish (stop 81 80 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 155 159 true 81 1800337744203651762315275))
    (finish (stop 81 83 false 80 0)))
    (finish (stop 154 153 true 80 75))) (fork
    (finish (stop 162 160 true 84 10486409327940392382890027))
    (finish (stop 81 81 false 80 0)))) (fork (fork (fork
    (finish (stop 155 159 true 81 1788419767542154579148827))
    (finish (stop 81 81 false 80 0)))
    (finish (stop 81 80 false 80 0))) (fork
    (finish (stop 156 156 true 81 1746685302851410023415867))
    (finish (stop 81 80 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 154 157 true 80 906911702811516069912327))
    (finish (stop 82 84 false 80 0)))
    (finish (stop 161 162 true 83 5137934733362173992501319))) (fork
    (finish (stop 165 164 true 85 19393851722217944359370791))
    (finish (stop 82 82 false 80 0)))) (fork (fork (fork
    (finish (stop 156 159 true 81 1914062615973340364406807))
    (finish (stop 82 82 false 80 0)))
    (finish (stop 82 81 false 80 0))) (fork
    (finish (stop 155 156 true 80 1030010848843720233582647))
    (finish (stop 82 81 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 157 160 true 81 1220585266593715736051727))
    (finish (stop 83 87 false 80 0)))
    (finish (stop 156 157 true 80 79))) (fork
    (finish (stop 158 157 true 81 1261394329140827730739247))
    (finish (stop 83 85 false 80 0)))) (fork (fork
    (finish (stop 157 157 true 80 1033686905993486546239519))
    (finish (stop 84 85 false 80 0))) (fork
    (finish (stop 158 158 true 80 902562294038460941467711)) (fork
    (finish (stop 86 88 false 80 0))
    (finish (stop 159 165 true 80 1208925819614629174706175)))))))))).

Theorem result : confirms 862346668373792835760177 0 data=true.
Proof. vm_compute;reflexivity. Qed.
