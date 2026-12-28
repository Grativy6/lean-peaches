(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 151 151 145 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 264 262 true 139 455870741507530877877773150725195490656320))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 265 262 true 139 653480180464296769456862755286993906696224))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 265 262 true 139 652320812881238422428186035194760941011040))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork
    (finish (stop 270 266 true 141 1611721013013872190244976789506706848612368))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 266 263 true 139 673129601347097914910868568523874370584656))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 278 275 true 145 22614962308532072671404983601872620677496880))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 270 266 true 141 1526783177430453209598262480807450508263536))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 268 271 true 140 1025513437860639953891892669268579458138120))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 267 266 true 139 492045391692618232088157048009216789315656))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 271 268 true 141 1444787902197444203362764860919027664420904))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 273 271 true 142 2863525548305790421603320931863383674716264))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 267 264 true 139 607661442055751506334252426007510832381976))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 271 267 true 141 1503120249530926722627028826992755999768664))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 277 273 true 144 11391898539399274659067213070750338917597240))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 267 264 true 139 451894983271006279479361478669388184813688))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 135 135 false 139 0))
    (finish (stop 267 266 true 139 132))) (fork
    (finish (stop 271 271 true 140 990181703248232759569652628869211416952900)) (fork
    (finish (stop 139 140 false 139 0))
    (finish (stop 274 276 true 141 1418555632515469548865086686659360357419972))))) (fork (fork
    (finish (stop 272 271 true 141 1514801554749257502668046936123886968766500))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 270 269 true 140 906318360040535844490410057490474383442020))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 141 1580214971722128016514449830733674597842964))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 267 true 139 617986230120032532936314874604141183762516))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 268 267 true 139 451830051758406729506102923829539734814772))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 270 268 true 140 958490357024553416960460425483433109618804))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 271 273 true 141 1560986857903440942565125254133900259229708))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 272 272 true 141 1568590961904390200472576693490475109187660))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 268 true 139 483984069587402688020690877976775218954284))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 274 272 true 142 2995139473692182549545101670376748330516588))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 141 1571439162191963120965860903995669296971804))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 272 270 true 141 1789166197663925490733576424719432055521372))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 278 275 true 144 11393004636684957855202474271863507360153660))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 1001791288215242836436174844279125614526588))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 134 134 false 139 0))
    (finish (stop 266 266 true 139 130))) (fork
    (finish (stop 267 266 true 139 594909331927352451798979496957048673796162))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 268 267 true 139 633008325678801259293586301727945409953826))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 267 true 139 642605258946096018731276814748269540278370))
    (finish (stop 137 135 false 139 0))))) (fork (fork (fork
    (finish (stop 273 272 true 140 1071951282169421552128775065376120409948178))
    (finish (stop 140 141 false 139 0))) (fork (fork
    (finish (stop 276 282 true 141 1525403052482851540340091057301995504271442))
    (finish (stop 275 281 true 140 808378756798117366396157891699644313677650)))
    (finish (stop 141 142 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 140 810688414955740526452982174701568529530930))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 271 true 140 906373985765818435415647958263961359482994))
    (finish (stop 139 139 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 268 272 true 139 584137320958704151618103089780022098034698))
    (finish (stop 138 142 false 139 0)))
    (finish (stop 269 270 true 139 138))) (fork
    (finish (stop 277 276 true 143 5784900930860076813363468855734228154843210))
    (finish (stop 138 140 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 1088818205498945539504190513505064062025770))
    (finish (stop 138 139 false 139 0))) (fork
    (finish (stop 273 271 true 141 1631440774446075926423764294578036113670250))
    (finish (stop 138 139 false 139 0))))) (fork (fork (fork
    (finish (stop 279 276 true 144 11555003809206564898658515238572110985035802))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 271 269 true 140 752454470735495098381915061516981525020762))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 1097968213155011918261949069316942978875450))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 273 270 true 141 1644244396961974655455026103110303997755514))
    (finish (stop 138 138 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 268 271 true 139 544315880314532399169246598633314953695238))
    (finish (stop 138 141 false 139 0)))
    (finish (stop 269 269 true 139 134))) (fork
    (finish (stop 269 268 true 139 565791140813191319011765012607834660012102))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 275 273 true 142 2930603072759685928359911197219194394378278))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 271 270 true 140 1052587756843350830658504345209724299378790))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 711913701201120512354271296060728662818838))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 1043605203851623157519357281970221440041046))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 273 270 true 141 1591475524937925635507583477726192995401782))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 872483988785286220320092493455053694173302))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 278 281 true 144 11183380865799422462152148891579472101244942))
    (finish (stop 138 137 false 139 0)))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 272 true 141 1633319555179329599757557955499582757535822))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 269 265 true 139 562354157997727071148314873468341805121582))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 271 true 141 1709488223907081466160636568857104430923886))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 269 265 true 139 533338775071862498485024868692815645769758))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 275 272 true 142 2893758368599145166828370869569019281670238))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 269 265 true 139 470211493040319474882568637340429357940798))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 269 true 140 1045347431181122959759486794030391945592958))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 134 133 false 139 0))
    (finish (stop 266 265 true 139 129))) (fork
    (finish (stop 271 269 true 141 1603629549016488273134582018330602489512001))
    (finish (stop 136 134 false 139 0)))) (fork (fork
    (finish (stop 268 266 true 139 544324908550755820735734127877902982709281))
    (finish (stop 137 137 false 139 0))) (fork
    (finish (stop 270 268 true 140 1115580595564491205825443215017491734462561))
    (finish (stop 137 137 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 886212134746503555469927048739453266821137))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 268 true 139 549548332248149611595762880454942751981649))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 966721828647948696582072354767976016117809))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 268 true 139 534136977826210594367665829103053664419953))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 275 283 true 140 793667862481248700737477657113782710621193))
    (finish (stop 143 150 false 139 0))) (fork (fork (fork (fork (fork (fork
    (finish (stop 274 292 true 139 522673715590561479879743397015195972796553))
    (finish (stop 277 295 true 140 891093163984791061391943009127182008049801)))
    (finish (stop 148 163 false 139 0)))
    (finish (stop 147 161 false 139 0)))
    (finish (stop 146 158 false 139 0)))
    (finish (stop 145 156 false 139 0)))
    (finish (stop 144 151 false 139 0)))) (fork
    (finish (stop 277 281 true 141 1568392721955490496544320974336021124612169))
    (finish (stop 142 146 false 139 0)))) (fork (fork
    (finish (stop 272 273 true 139 662996406342425074017047483388215240425513))
    (finish (stop 141 144 false 139 0))) (fork
    (finish (stop 272 273 true 139 547079442360106544689714543107164893872233))
    (finish (stop 141 144 false 139 0))))) (fork (fork (fork
    (finish (stop 273 274 true 140 940092183344489387201368953793304126816281))
    (finish (stop 140 140 false 139 0))) (fork
    (finish (stop 275 275 true 141 1602247887044654978518847329409792212992089))
    (finish (stop 140 140 false 139 0)))) (fork (fork
    (finish (stop 275 275 true 141 1523942217768837482648462797271028484538425))
    (finish (stop 140 140 false 139 0))) (fork
    (finish (stop 273 274 true 140 895623189735910035835601966760413932552313))
    (finish (stop 140 140 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 269 274 true 139 476920295840625180610478134091084872579077))
    (finish (stop 139 142 false 139 0)))
    (finish (stop 270 272 true 139 133))) (fork
    (finish (stop 274 274 true 141 1626688001800601243568551650740108391350341))
    (finish (stop 139 140 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 140 836730633713606450418082060324389487902757))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 271 true 140 1002481728697709646605251058498007327572069))
    (finish (stop 139 139 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 140 1139112773798336341633431555350495062130709))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 270 269 true 139 496165583176499979649769260920826029408341))
    (finish (stop 139 138 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 873558902410869692048271546136061942956085))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 272 270 true 140 1001110723481400959509248095064262078103669))
    (finish (stop 139 138 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 274 true 139 648561164700118748890276375523455620612109))
    (finish (stop 139 138 false 139 0)))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 272 272 true 140 883137353374827961841819953209892359110733))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 270 270 true 139 649320756224813288400532904902168705761325))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 270 true 139 643338374591924572990205194333325092716653))
    (finish (stop 139 137 false 139 0))))) (fork (fork (fork
    (finish (stop 282 279 true 145 22385062528751887457636097666348930931097629))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 269 true 139 537816636712572508761466143928591717498973))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 139 681180058035229482531494189530476353421373))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 272 270 true 140 871122859317602466466238995025326621327485))
    (finish (stop 139 137 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 136 136 false 139 0))
    (finish (stop 268 268 true 139 131))) (fork
    (finish (stop 273 272 true 141 1634805004800581666759677399767377860624451))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 271 272 true 139 564235891322981575550195275166421574746147))
    (finish (stop 140 141 false 139 0))) (fork
    (finish (stop 276 278 true 141 1597390028092415032209770292088015056535651)) (fork
    (finish (stop 142 144 false 139 0))
    (finish (stop 275 280 true 140 908340534399211809876327542462709911390179)))))) (fork (fork (fork
    (finish (stop 270 268 true 139 627928812682271490551139415409427421855763))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 274 271 true 141 1693107087394258254387193499719424282722387))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 1112753448867135036663639017676495732604979))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 276 276 true 142 2843782275654147856471354516133215914164339))
    (finish (stop 139 139 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 271 275 true 140 1011611374815593268891241771301651054395403))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 271 true 139 139))) (fork
    (finish (stop 272 272 true 140 958937408951635595613142580221591668392011))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 274 272 true 141 1524013712564990266481391299549490025857067))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 272 271 true 140 743632946864882776577384374404423002095723))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 139 677437556644642018774541167217727099633691))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 270 true 140 1073682570620866902547257619304138491822171))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 139 686493048656169317768675120103263920193595))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 278 275 true 143 5814745085944996463662145291794055197360251))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 269 272 true 139 653764400282518490008044023753249361715207))
    (finish (stop 139 142 false 139 0)))
    (finish (stop 270 270 true 139 135))) (fork
    (finish (stop 272 272 true 140 1048154231772942780597935302809025146519623))
    (finish (stop 139 140 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 139 579319129812278180876924449895710654988327))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 665412323919051383269445351011782536200295))
    (finish (stop 139 139 false 139 0))))) (fork (fork (fork
    (finish (stop 270 267 true 139 684011869059982439998887463422237006102551))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 270 267 true 139 668775699881708138589592468647989462696023))
    (finish (stop 139 138 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 803829764393258853348920632693574942588983))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 270 267 true 139 574396635362544126326176337344824740937847))
    (finish (stop 139 138 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 277 279 true 143 5838554427706758034400329689953809373069327))
    (finish (stop 139 138 false 139 0)))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 272 272 true 140 703217694973514782065957823310445074710607))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 274 272 true 141 1807541919185098815193837807462777670860847))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 596653228923966757702077682762158830518383))
    (finish (stop 139 137 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 140 834442444032812910621940682162122866556959))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 621332575945918077444936497726546776162399))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 779105136061691023946841156946134407577663))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 127))
    (finish (stop 139 137 false 139 0)))))))))).

Theorem result : confirms 445546581992395530695971504563591004024900 0 data=true.
Proof. vm_compute;reflexivity. Qed.
