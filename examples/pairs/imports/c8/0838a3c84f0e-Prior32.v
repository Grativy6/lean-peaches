(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 97 97 86 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 153 149 true 83 5127309408775717290770496))) (fork
    (finish (stop 150 146 true 81 2069746186249066147479584))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 148 149 true 80 953998499380470170517520))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 149 146 true 80 1084353245517010171854896))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 151 150 true 81 1396305896470407031138312))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 156 155 true 83 5629060847580617094725704))) (fork
    (finish (stop 156 154 true 83 5414673357643725362167848))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 151 147 true 81 1741172005881411759243288))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 152 151 true 81 1392145799283740082438200))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 77 77 false 80 0)) (fork
    (finish (stop 161 161 true 85 19622023032133734568558660))
    (finish (stop 156 158 true 82 2978744128641283213863620)))) (fork
    (finish (stop 151 149 true 80 1195830255392778839130148))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 150 152 true 80 914325011733936179511316))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 163 159 true 86 39017040936099557660426292))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 150 151 true 80 1123933791900633469992972))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 149 true 80 906694364710971881029708))) (fork
    (finish (stop 157 155 true 83 5161838820822628427628588))
    (finish (stop 78 77 false 80 0)))) (fork (fork
    (finish (stop 155 150 true 82 2908329834190624343982108))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 151 147 true 80 1038754605534658561048636))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 75 73 false 80 0))
    (finish (stop 153 149 true 82 2681123570649241070075970))) (fork
    (finish (stop 150 148 true 80 1019519934204909956628514))
    (finish (stop 77 74 false 80 0)))) (fork (fork (fork
    (finish (stop 150 152 true 80 1027297793204870736510994))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 157 154 true 83 4887644680069665859305522))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 156 159 true 82 2672883302188060413887498))
    (finish (stop 80 82 false 80 0)))
    (finish (stop 153 152 true 80 1152257421820193432141898))) (fork
    (finish (stop 153 151 true 80 979524431646906216611882))
    (finish (stop 80 80 false 80 0)))) (fork (fork (fork
    (finish (stop 161 163 true 84 10287518239027431670284314))
    (finish (stop 81 81 false 80 0)))
    (finish (stop 81 80 false 80 0))) (fork
    (finish (stop 155 157 true 80 1201723807205726353358906)) (fork (fork
    (finish (stop 84 87 false 80 0))
    (finish (stop 158 164 true 81 1293198137285024333315450)))
    (finish (stop 83 85 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 78 80 false 80 0)) (fork
    (finish (stop 80 82 false 80 0))
    (finish (stop 154 158 true 81 1237029647845654510778758))))
    (finish (stop 158 158 true 83 5026959121014737329979462))) (fork
    (finish (stop 152 151 true 80 946273599645302841671718))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 161 161 true 85 19785848668833447415906326))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 153 true 81 1633912141763103210602550))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 151 152 true 80 1148892889245863566409742))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 160 159 true 84 10275869466724347985002574))) (fork
    (finish (stop 154 152 true 81 2065306847209070234959918))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 152 149 true 80 976256654326661906432030))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 160 158 true 84 10491069183088243614154814))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 74 71 false 80 0))
    (finish (stop 158 153 true 85 19369966721110567255277633))) (fork
    (finish (stop 155 151 true 83 5114069999767311328739361))
    (finish (stop 76 72 false 80 0)))) (fork (fork (fork
    (finish (stop 151 151 true 81 1256756745400737725415441))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 152 148 true 81 1645107315817610355933233))
    (finish (stop 77 74 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 151 true 81 1776789905789653469267977))
    (finish (stop 78 78 false 80 0)))
    (finish (stop 157 156 true 83 5477945120128788447887433))) (fork
    (finish (stop 153 152 true 81 1217682967248886093053993))
    (finish (stop 78 76 false 80 0)))) (fork (fork (fork
    (finish (stop 152 148 true 81 1970362654098934810542105))
    (finish (stop 78 76 false 80 0)))
    (finish (stop 78 75 false 80 0))) (fork
    (finish (stop 151 147 true 80 1075885595512026674757689))
    (finish (stop 78 75 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 78 78 false 80 0)) (fork (fork (fork (fork
    (finish (stop 156 162 true 82 2963506328929586886213701))
    (finish (stop 153 161 true 80 997767973053216468923461)))
    (finish (stop 82 87 false 80 0)))
    (finish (stop 81 85 false 80 0)))
    (finish (stop 80 81 false 80 0)))) (fork
    (finish (stop 154 152 true 81 1807033873768322804219941))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 155 true 81 2052735885827998897668117))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 158 156 true 83 5410577971059571355025461))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 154 true 81 1471458037814564611244045))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 154 152 true 81 1511157274518286468382797))) (fork
    (finish (stop 158 156 true 83 4976534452241405631791149))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 157 159 true 83 5338087162918774088138781))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 150 true 81 1353861887801765121753149))
    (finish (stop 79 77 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 76 74 false 80 0))
    (finish (stop 152 149 true 81 1500531949931829766651971))) (fork
    (finish (stop 151 149 true 80 1056022158844904203092003))
    (finish (stop 78 75 false 80 0)))) (fork (fork (fork
    (finish (stop 159 160 true 84 10437682024779464851849235))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 154 true 82 2895389726839179814371379))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 156 158 true 82 2934284662691122604967947))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 155 156 true 81 1851167661284900923768907))) (fork
    (finish (stop 153 151 true 80 1129116630795272629256235))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 154 151 true 81 1906843607034705278402587))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 157 156 true 82 2985437201790218329391163))
    (finish (stop 80 78 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 80 81 false 80 0))
    (finish (stop 154 154 true 80 1193578128545302827761735))) (fork
    (finish (stop 155 156 true 80 1031924889581238047735847))
    (finish (stop 82 82 false 80 0)))) (fork (fork (fork
    (finish (stop 157 163 true 80 897309558733134346846231))
    (finish (stop 85 88 false 80 0))) (fork
    (finish (stop 86 88 false 80 0))
    (finish (stop 161 167 true 81 1724196880696399087425751)))) (fork
    (finish (stop 159 162 true 81 1623990576676017186799671))
    (finish (stop 84 85 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 159 166 true 81 1739306735465103885046799))
    (finish (stop 85 90 false 80 0)))
    (finish (stop 160 164 true 81 1756720331627508019494991))) (fork
    (finish (stop 160 163 true 81 1596328123994372690673711))
    (finish (stop 85 88 false 80 0)))) (fork (fork (fork
    (finish (stop 169 178 true 84 10312185730715103577243679)) (fork (fork (fork (fork (fork (fork
    (finish (stop 95 111 false 80 0))
    (finish (stop 164 185 true 81 1724693336747585671520415)))
    (finish (stop 94 104 false 80 0)))
    (finish (stop 93 103 false 80 0)))
    (finish (stop 92 101 false 80 0)))
    (finish (stop 91 100 false 80 0)))
    (finish (stop 90 97 false 80 0))))
    (finish (stop 88 93 false 80 0))) (fork
    (finish (stop 163 169 true 81 1747448392772271680258111)) (fork
    (finish (stop 89 95 false 80 0))
    (finish (stop 162 169 true 80 1208925819614629174706175)))))))))).

Theorem result : confirms 862346668373792835760207 0 data=true.
Proof. vm_compute;reflexivity. Qed.
