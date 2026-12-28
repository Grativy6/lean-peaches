(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 150 150 147 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 266 263 true 140 1124416908994175080829088638615677032202304))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 273 270 true 143 5954785273013234274471765544507392034603040))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 275 271 true 144 11522500804084582305965805679458711733534816))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork
    (finish (stop 266 263 true 139 450488294602843896747855645760706422243344))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 276 275 true 144 11445512872293714239671551643062898534645840))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 270 266 true 141 1409325184473673762207379691261623734894640))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 266 263 true 139 454335445871267385022012868432062897455216))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 266 269 true 139 687877050910024943333334801671909880131592))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 269 268 true 140 1141128297501560274605110053950921929392200))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 140 1008090693980157957228463401815140697374760))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 269 267 true 140 736798160356493909855465569110388054687848))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 267 264 true 139 670095819756124739187562233872660782120984))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 269 266 true 140 706285763086969696341522250384308726399064))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 269 266 true 140 796079637332128788829512250184433647222840))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 271 267 true 141 1617021807608299578377956134515762540839032))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 136 139 false 139 0)) (fork
    (finish (stop 138 141 false 139 0))
    (finish (stop 270 275 true 140 973386611007186334541343296811924374044420))))
    (finish (stop 268 270 true 139 132))) (fork
    (finish (stop 268 269 true 139 509429773848532604277575176789036474826820))
    (finish (stop 137 137 false 139 0)))) (fork (fork
    (finish (stop 268 268 true 139 573219051516721925110401086632797461807140))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 278 277 true 144 11490581906675227805305379598274724590780516))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 140 729179304498257459457708460752911829303316))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 270 268 true 140 1082785824657244612747382895994204497903700))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 1008353524561643363847106536234178169536564))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 267 true 139 452235265637927217942824853276819953025140))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 272 true 140 876532689222578049338764330140902424117260))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 272 272 true 141 1468452130077866095878792579913836398641228))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 276 275 true 143 5723850927926812746897550259670444691947564))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 269 true 140 807993501806790510685450260359667146293356))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 141 1608749810033542101201421834348842230743068))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 272 270 true 141 1681746502152130570235950739092631757783132))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 267 true 139 549037092232320590146105639102104379326524))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 958235145249362713112862894527859283460220))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 136 137 false 139 0))
    (finish (stop 268 269 true 139 130))) (fork (fork (fork (fork
    (finish (stop 274 283 true 141 1516533463920322570669266236547063288430658))
    (finish (stop 273 279 true 140 820628056865449605136233435430477461853250)))
    (finish (stop 141 146 false 139 0)))
    (finish (stop 140 144 false 139 0)))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 273 271 true 141 1540013200860814782831100160743284783710242))
    (finish (stop 138 139 false 139 0))) (fork
    (finish (stop 271 270 true 140 1028431621512165659403649572594208844284002))
    (finish (stop 138 139 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 1052724872286803612581280207172975068184594))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 271 269 true 140 1038676378662659256530464589868789722513490))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 273 270 true 141 1407889738188483407038428674427948787302450))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 279 278 true 144 11259518168455202582923736541657920406814834))
    (finish (stop 138 138 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 272 275 true 141 1639940893460230452758920345449101434142730))
    (finish (stop 138 142 false 139 0)))
    (finish (stop 269 270 true 139 138))) (fork
    (finish (stop 271 271 true 140 1014760449685535361603643668697095035945034))
    (finish (stop 138 140 false 139 0)))) (fork (fork
    (finish (stop 269 268 true 139 560575903643967560689668120316489788031018))
    (finish (stop 138 139 false 139 0))) (fork
    (finish (stop 271 270 true 140 762056794577209339591009648651379985612906))
    (finish (stop 138 139 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 1075275085150422736167088551335283468009498))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 271 269 true 140 797623571741986344690705891738284804014170))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 1082508790251210026957402032942263849451578))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 275 273 true 142 3070708079094548694293492457464276340179066))
    (finish (stop 138 138 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 272 275 true 141 1440702832127827394109603256870874616742918))
    (finish (stop 138 141 false 139 0)))
    (finish (stop 269 269 true 139 134))) (fork
    (finish (stop 269 268 true 139 692649365358355153245192351782156640452678))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 139 602972566494178808430979520883024885448742))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 273 271 true 141 1735188447398724707381504281519407543353446))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 827056403920118119777260169581480133001238))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 996992310535756527910179195800280285315158))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 285 282 true 147 89356330741408560815723436291846172162654262))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 273 270 true 141 1740884589167521179078624491620926169809014))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork
    (finish (stop 269 265 true 139 522129710769418758073528764066108918202382))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 658443762610732806839293581532748006293582))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 862938463053785201729497696464977530978350))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 453209589758837561277663343852005445599342))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 277 273 true 143 5779557963041170796763184672841279742148638))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 459242936769064363028720229827674233634910))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 966557648342170899845181012289081965543486))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 270 true 141 1742245718635204932932477990050653242654846))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 132 129 false 139 0))
    (finish (stop 264 260 true 139 129))) (fork
    (finish (stop 269 266 true 141 1592622486437189482797282336888128725319745))
    (finish (stop 134 131 false 139 0)))) (fork (fork
    (finish (stop 266 263 true 139 690512499725855064566615390874555377516577))
    (finish (stop 135 132 false 139 0))) (fork
    (finish (stop 270 266 true 141 1771632388683843227407866754877715283705953))
    (finish (stop 135 132 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 272 268 true 142 2990711145690987159641499928455722193387537))
    (finish (stop 136 133 false 139 0)))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 267 264 true 139 456392632404788563483325752079874514747473))
    (finish (stop 136 132 false 139 0)))) (fork (fork
    (finish (stop 267 264 true 139 497476860303806156300540806771603501219889))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 271 267 true 141 1744898857714791625014793988942972810428529))
    (finish (stop 136 132 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 267 270 true 139 499095961663453168774404132353863103229961))
    (finish (stop 137 140 false 139 0)))
    (finish (stop 268 268 true 139 137))) (fork
    (finish (stop 268 267 true 139 679094837742081127097694013666719436898377))
    (finish (stop 137 138 false 139 0)))) (fork (fork
    (finish (stop 268 266 true 139 575806257461798506850630413945899478679593))
    (finish (stop 137 137 false 139 0))) (fork
    (finish (stop 268 266 true 139 677482441042338614271279913388614155763817))
    (finish (stop 137 137 false 139 0))))) (fork (fork (fork
    (finish (stop 268 265 true 139 490861773456364691597954747487060699906073))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 270 267 true 140 976100473377838735861198453626868835811417))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 270 267 true 140 801302436971748760742787459040454765445177))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 270 267 true 140 985457734603037790189932863122400740376697))
    (finish (stop 137 136 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 137 140 false 139 0)) (fork (fork (fork
    (finish (stop 141 147 false 139 0))
    (finish (stop 271 280 true 140 1033623184315442345731303203495094843820293)))
    (finish (stop 140 143 false 139 0)))
    (finish (stop 139 142 false 139 0))))
    (finish (stop 269 271 true 139 133))) (fork
    (finish (stop 269 270 true 139 545299830745761884763443424632975273230405))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 1010658799649039056671752108534085376278565))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 269 true 139 496535260945983684573320803330082601959525))
    (finish (stop 138 137 false 139 0))))) (fork (fork (fork
    (finish (stop 273 271 true 141 1770290036429479884156325956141858429075477))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 269 true 140 1082723818482437666390522631071150412660821))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 273 271 true 141 1588695344160358008868377317384640719224885))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 271 true 141 1665682186077993778653218703378505395077237))
    (finish (stop 138 136 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 273 true 140 805095290646190739615210240703847620870157))
    (finish (stop 138 136 false 139 0)))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 271 271 true 140 775750454308394338881566667246792328872013))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 269 269 true 139 600599165161513180555174022742935123001389))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 269 true 139 552727892882257373995066700599899633746029))
    (finish (stop 138 135 false 139 0))))) (fork (fork (fork
    (finish (stop 273 271 true 141 1498744691984053282914553424251617554726941))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 268 true 139 610149631650398150149986636008348654239837))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 273 271 true 141 1631656537223759370097976859991309725728829))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 279 276 true 144 11237484885197071817414483035826713415123069))
    (finish (stop 138 135 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 137 138 false 139 0))
    (finish (stop 269 270 true 139 131))) (fork
    (finish (stop 270 270 true 139 461646574339841375317421730304270236909635))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 274 274 true 140 1118514241397255560051921374523918051704867))
    (finish (stop 141 143 false 139 0))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 273 287 true 139 650664258000839219713077010843815456538723))
    (finish (stop 276 291 true 140 891093163984791061391943009127182008049763)))
    (finish (stop 147 161 false 139 0)))
    (finish (stop 146 155 false 139 0)))
    (finish (stop 145 153 false 139 0)))
    (finish (stop 144 150 false 139 0)))
    (finish (stop 143 148 false 139 0)))
    (finish (stop 142 144 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 274 273 true 141 1568807452112644721561697777147093014544403))
    (finish (stop 140 141 false 139 0)))
    (finish (stop 140 140 false 139 0))) (fork
    (finish (stop 271 271 true 139 500575394440769104383436856568548721426515))
    (finish (stop 140 140 false 139 0)))) (fork (fork
    (finish (stop 273 272 true 140 839455492317467925920639634809111000907827))
    (finish (stop 140 140 false 139 0))) (fork
    (finish (stop 273 272 true 140 1098048662758003304288376936356387047342195))
    (finish (stop 140 140 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 274 true 139 565256058981363868673175533000975263162379))
    (finish (stop 140 144 false 139 0)))
    (finish (stop 271 274 true 139 139))) (fork
    (finish (stop 271 273 true 139 539077379720385189731047387934119763640395))
    (finish (stop 140 142 false 139 0)))) (fork (fork
    (finish (stop 281 280 true 144 11529744011583179502865041189261338589790251))
    (finish (stop 140 141 false 139 0))) (fork
    (finish (stop 275 276 true 141 1620933102524271561612596615034608088514667))
    (finish (stop 140 141 false 139 0))))) (fork (fork (fork
    (finish (stop 273 272 true 140 1059254583630357731350414310206757077516315))
    (finish (stop 140 140 false 139 0))) (fork
    (finish (stop 273 272 true 140 846619481942620923518980850776997288214619))
    (finish (stop 140 140 false 139 0)))) (fork (fork
    (finish (stop 275 275 true 141 1721099593082720047191047940239206381518907))
    (finish (stop 140 140 false 139 0))) (fork
    (finish (stop 271 271 true 139 664231180229671880680507233706811548762235))
    (finish (stop 140 140 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 140 144 false 139 0)) (fork
    (finish (stop 142 146 false 139 0))
    (finish (stop 272 279 true 139 487334637040916400907060789738191907364615))))
    (finish (stop 272 275 true 139 135))) (fork
    (finish (stop 274 275 true 140 779235648616469435962456857441943697752135))
    (finish (stop 141 143 false 139 0)))) (fork (fork
    (finish (stop 274 274 true 140 1115661017078905429933360303757506641920039))
    (finish (stop 141 142 false 139 0))) (fork
    (finish (stop 276 276 true 141 1802253167419522169956698642687022583513191))
    (finish (stop 141 142 false 139 0))))) (fork (fork (fork
    (finish (stop 274 273 true 140 1080970567647677747979728352432543133335575))
    (finish (stop 141 141 false 139 0))) (fork
    (finish (stop 272 272 true 139 549175893291868601772026369929670538821719))
    (finish (stop 141 141 false 139 0)))) (fork (fork
    (finish (stop 272 272 true 139 521746605872513242046683437841779341131831))
    (finish (stop 141 141 false 139 0))) (fork
    (finish (stop 272 272 true 139 544111504706580603077935997283397370118263))
    (finish (stop 141 141 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 272 278 true 139 542132733853268083772605862637891941859343))
    (finish (stop 142 142 false 139 0)))
    (finish (stop 142 141 false 139 0))) (fork
    (finish (stop 273 276 true 139 603383829321113822014408517588954520748111))
    (finish (stop 142 141 false 139 0)))) (fork (fork
    (finish (stop 279 281 true 142 2991466768562085354546999950080536356061231))
    (finish (stop 142 141 false 139 0))) (fork
    (finish (stop 273 275 true 139 588682679400741982784694116701070279311471))
    (finish (stop 142 141 false 139 0))))) (fork (fork (fork
    (finish (stop 274 275 true 139 692370123488693021145983723281148773662751))
    (finish (stop 143 146 false 139 0))) (fork
    (finish (stop 278 278 true 141 1816002092085729738370868714625274526826591))
    (finish (stop 143 146 false 139 0)))) (fork (fork
    (finish (stop 275 278 true 139 549655837134350111141960239340880121561151))
    (finish (stop 144 147 false 139 0))) (fork
    (finish (stop 278 280 true 140 1105237127759208129329040724938383150809215)) (fork
    (finish (stop 146 150 false 139 0))
    (finish (stop 277 282 true 139 696898287454081973172991196020261297061887))))))))))).

Theorem result : confirms 445546581992395530695971504563591004024881 0 data=true.
Proof. vm_compute;reflexivity. Qed.
