(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 152 152 145 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 264 262 true 139 536379573011878645737917459803764328235072))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 267 263 true 140 1089552894521119754722990487655897548980256))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 265 262 true 139 592641011496214709852034818377740242124896))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork
    (finish (stop 268 265 true 140 702722290620734402131663514699648694485008))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 270 266 true 141 1610926502536289491651703951258988190892112))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 266 263 true 139 614104919073283951105201681027063122755632))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 272 271 true 142 3122936105504929608771628844476811639259248))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 268 271 true 140 1036548373841592831611742721470876112064520))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 271 269 true 141 1459315063935344049489176812015714027176008))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 267 265 true 139 628094611491555831305023990209925833818152))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 269 267 true 140 735986458973192877321952653680233735520360))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 271 267 true 141 1533953985756990844576685747151073431257112))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 269 266 true 140 1106171428880764544172956223432629004795992))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 267 264 true 139 501668690323183054178296644614277358944312))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 267 264 true 139 495451126236886402802673428420654515880056))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 135 135 false 139 0))
    (finish (stop 267 266 true 139 132))) (fork (fork
    (finish (stop 271 273 true 140 905733505871599190333870044083992982978628))
    (finish (stop 276 280 true 142 3103919107244708827889439004012525292686148)))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 268 268 true 139 567551778331010060355102687677453137084452))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 280 279 true 145 22357043431075887158623346496369366195503204))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 275 272 true 143 5931568995616852210374563361275359935856660))
    (finish (stop 137 136 false 139 0)))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 274 271 true 142 3099484759574883399362042886466570037493844))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 949309740556625633317368597530668714426420))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 267 true 139 695771102113656364512768767633143564861556))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 272 true 140 1088431752356521884681296529011968642547724))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 270 true 140 965780694637523467497466480402658421112908))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 140 1095393729784725438465651750530757974556716))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 269 true 140 737708743841168879646336219312636041363564))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 274 271 true 142 2925932198365924269858503120934459997683740))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 267 true 139 487028601038811689618797582908304165699676))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 267 true 139 482513482521136805087981787871661770407996))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 267 true 139 566229858556441603203055346766462303862908))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 133 131 false 139 0))
    (finish (stop 265 262 true 139 130))) (fork
    (finish (stop 268 266 true 140 880046577090111035817911516471989448474690))
    (finish (stop 135 133 false 139 0)))) (fork (fork
    (finish (stop 271 268 true 141 1634827566916186329622662070197962347118626))
    (finish (stop 136 134 false 139 0))) (fork
    (finish (stop 275 273 true 143 5848324084626112046234422203820093864935522))
    (finish (stop 136 134 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 273 270 true 142 3045969427480869771078142324666879072796690))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 272 269 true 141 1484262912666203540697040314653000507326546))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 835572259688890523148854485409277044326450))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 266 true 139 516830429321090989702458261178203578040434))
    (finish (stop 137 134 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 276 true 139 608985498316346917165967857050932731208714))
    (finish (stop 140 145 false 139 0)))
    (finish (stop 271 274 true 139 138))) (fork
    (finish (stop 271 273 true 139 633281908024672667094603011708336360915018))
    (finish (stop 140 143 false 139 0)))) (fork (fork (fork (fork (fork
    (finish (stop 275 284 true 140 1111633898362030592465943637112455197360170))
    (finish (stop 276 285 true 140 872968242020035375892479032872830395311146)))
    (finish (stop 144 151 false 139 0)))
    (finish (stop 143 148 false 139 0)))
    (finish (stop 142 146 false 139 0))) (fork
    (finish (stop 272 274 true 139 499049089402781672596656421873265112252522))
    (finish (stop 141 143 false 139 0))))) (fork (fork (fork
    (finish (stop 270 270 true 139 633813785652315123498272100785991664533530))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 271 true 140 869143184778765396633194108566305746452570))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 270 270 true 139 633078519668128089221065862300357835620410))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 270 true 139 612508260457689234234074293377182780620922))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 137 138 false 139 0)) (fork
    (finish (stop 269 271 true 139 134))
    (finish (stop 272 275 true 140 969801714900477592118629941675088790837638)))) (fork
    (finish (stop 271 271 true 140 811217007618374256982305399350874513342534))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 1111216902941989099056924991543212307906598))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 273 271 true 141 1575565021247670437046799624269758931664998))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 269 266 true 139 612857237379857136272913529748400411508758))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 982717901078343374073342946305043362480214))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 698945227771838205225478034615437830914102))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 1019018083040615346149008183780358880231542))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 274 true 140 1067077531427610414829467136531240566456334))
    (finish (stop 138 137 false 139 0)))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 271 true 140 1021611297451901814579536649113627948744782))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 273 271 true 141 1802324283693140579674333626095094623895598))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 270 true 140 944503887745905585916798341643398253903982))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 273 270 true 141 1641195953643942371370339982272063611076638))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 627246666677405038546228868529497437110366))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 275 272 true 142 3059660823927267059241360297132744712912958))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 269 true 140 1132459717112883206406110693532924607725694))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 133 132 false 139 0))
    (finish (stop 265 264 true 139 129))) (fork
    (finish (stop 266 264 true 139 688361500218424479496516564368805622448193))
    (finish (stop 135 133 false 139 0)))) (fork (fork
    (finish (stop 271 268 true 141 1582872042755557753145989780108469738668065))
    (finish (stop 136 133 false 139 0))) (fork
    (finish (stop 269 267 true 140 884975257163251131921211249178598612926561))
    (finish (stop 136 133 false 139 0))))) (fork (fork (fork
    (finish (stop 268 265 true 139 543790848491206216971287278156322012397585))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 270 267 true 140 1096692030069040791977500246192363570987089))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 272 268 true 141 1627759571862822263604966673228265001320497))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 268 265 true 139 603336587286773314711038024661248403046513))
    (finish (stop 137 136 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 268 271 true 139 689234743546059062464054760975530129747977))
    (finish (stop 138 141 false 139 0)))
    (finish (stop 269 271 true 139 137))) (fork
    (finish (stop 273 274 true 141 1815290307929768549494238618294026953031753))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 269 269 true 139 601954497898660001629399268925837565493289))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 269 true 139 688438685874345519910931599570916163453033))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 1102515501934667042022001401425447010435097))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 762559131598701078477416955773513524838489))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 974382587485551423832519303787772001648697))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 273 272 true 141 1442797235744779085084708335510697216573561))
    (finish (stop 138 137 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 137 139 false 139 0))
    (finish (stop 269 271 true 139 133))) (fork
    (finish (stop 270 271 true 139 591567239342424202072401836830978681602117))
    (finish (stop 139 140 false 139 0)))) (fork (fork (fork
    (finish (stop 273 278 true 139 457360674887206470009700138903268631773221))
    (finish (stop 278 283 true 141 1490939880787411825221495837173326441984805)))
    (finish (stop 142 145 false 139 0))) (fork
    (finish (stop 278 280 true 142 3156031742643501551926490550451203534225509))
    (finish (stop 141 144 false 139 0))))) (fork (fork (fork
    (finish (stop 271 271 true 139 578121141780247956830118062568411842478101))
    (finish (stop 140 139 false 139 0))) (fork
    (finish (stop 273 273 true 140 823456932067140847713879392775025054449749))
    (finish (stop 140 139 false 139 0)))) (fork (fork
    (finish (stop 273 273 true 140 702813545589089828181800881648749663748149))
    (finish (stop 140 139 false 139 0))) (fork
    (finish (stop 273 273 true 140 1098633523076148667272454611462910398955637))
    (finish (stop 140 139 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 274 280 true 140 739432324211527603530748546180435518418957))
    (finish (stop 142 148 false 139 0)))
    (finish (stop 273 278 true 139 141))) (fork
    (finish (stop 275 278 true 140 1051628395851155647508921566785814025732173))
    (finish (stop 142 146 false 139 0)))) (fork (fork
    (finish (stop 284 285 true 144 11307970153637249466874213034120266855219245))
    (finish (stop 143 147 false 139 0))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 277 294 true 140 705294798489375669134423380453967144157293))
    (finish (stop 278 294 true 140 891093163984791061391943009127182008049773)))
    (finish (stop 149 164 false 139 0)))
    (finish (stop 148 159 false 139 0)))
    (finish (stop 147 157 false 139 0)))
    (finish (stop 146 154 false 139 0)))
    (finish (stop 145 152 false 139 0)))
    (finish (stop 144 148 false 139 0))))) (fork (fork (fork
    (finish (stop 274 274 true 140 863469362693038616521570005220764134932509))
    (finish (stop 141 143 false 139 0))) (fork
    (finish (stop 272 272 true 139 547750116796497549555102986340347565572189))
    (finish (stop 141 143 false 139 0)))) (fork (fork
    (finish (stop 280 279 true 143 5718709104561738482792862307295037715644477))
    (finish (stop 141 143 false 139 0))) (fork
    (finish (stop 274 274 true 140 1078014538405533052251970756343841693892733))
    (finish (stop 141 143 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 136 136 false 139 0))
    (finish (stop 268 268 true 139 131))) (fork
    (finish (stop 275 276 true 142 3096527134325265475595276904915550030790723))
    (finish (stop 138 137 false 139 0)))) (fork (fork (fork
    (finish (stop 274 276 true 140 786319346997808744607335726477438829461539))
    (finish (stop 273 276 true 139 448255210980853416248531344981946689382179)))
    (finish (stop 141 143 false 139 0))) (fork
    (finish (stop 273 273 true 140 994836317152932593936665395806549307293795))
    (finish (stop 140 141 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 140 810862058838654742751729655459552878919699))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 270 true 140 708512173343180021436397837976806281445459))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 1067382017656517421543377779623713327546419))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 274 271 true 141 1456844517204234076029555768523739898052723))
    (finish (stop 139 139 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 273 true 139 670723400817871443295271274615748399153163))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 271 true 139 139))) (fork
    (finish (stop 274 273 true 141 1630945509022994321949904871273421097402443))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 140 717292589783858371799337525162149006016555))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 270 269 true 139 570641815504700948656949251863356570075243))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 139 553368531405498581888175535487377987338267))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 274 271 true 141 1764556699079937467790957117952345977651291))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 139 637915574958069421871259333586439402160187))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 457339501141741294894775472388296476196987))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 279 283 true 144 11296445762025751656452730520073656843749383))
    (finish (stop 139 142 false 139 0)))
    (finish (stop 270 270 true 139 135))) (fork
    (finish (stop 274 273 true 141 1688255633667186152961330914377279821840455))
    (finish (stop 139 140 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 139 499915102053256787946417753793915242151975))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 274 272 true 141 1416253580743732304998689757555171920969831))
    (finish (stop 139 139 false 139 0))))) (fork (fork (fork
    (finish (stop 270 267 true 139 478938095232667370729726368534843107573783))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 270 267 true 139 511750483042567690463045485477812863238231))
    (finish (stop 139 138 false 139 0)))) (fork (fork
    (finish (stop 270 267 true 139 646644713689803164669661581051431967785015))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 274 271 true 141 1750412495441307456055598980629015679729783))
    (finish (stop 139 138 false 139 0)))))) (fork (fork (fork (fork
    (finish (stop 270 266 true 139 456880220903177311807608592829611264966671))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 691388522113878062198322516262500723327055))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 270 266 true 139 520906578810416609760595431393788847718447))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 683582081392308685958240856890372805099631))
    (finish (stop 139 137 false 139 0))))) (fork (fork (fork
    (finish (stop 274 271 true 141 1581083234378172075543684843009416292728863))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 272 270 true 140 985721020480973154109099440695555508928607))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 270 266 true 139 653924512849613895324966116608623863922751))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 127))
    (finish (stop 139 137 false 139 0)))))))))).

Theorem result : confirms 445546581992395530695971504563591004024886 0 data=true.
Proof. vm_compute;reflexivity. Qed.
