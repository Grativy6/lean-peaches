(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 153 153 145 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 268 265 true 141 1652223972425217365618549544207485532897344))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 273 270 true 143 5713436500538718703008537166936808645197856))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 269 265 true 141 1615106591430136059658885717490209331871840))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork
    (finish (stop 266 263 true 139 512083566018769794840174079399436695371792))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 266 263 true 139 534603371764032134175458656676787341230160))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 268 265 true 140 1067377834675417326203483034331185282023472))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 270 266 true 141 1693516220309729917031824423220775810498672))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 266 269 true 139 595823736097513634288547268532075891208200))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 275 273 true 143 5905753452039136710393546768422025090302024))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 140 828979256358337464346607887719233375698984))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 269 267 true 140 818235722743999140968936946808760123261032))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 273 270 true 142 2839263322544137809633561787592203328028696))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 267 264 true 139 485741320873475703185817506159031379558488))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 269 266 true 140 919487367972015782230755384940390615351352))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 271 267 true 141 1682356022057119763362924059142662037438584))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 136 139 false 139 0)) (fork (fork (fork (fork (fork (fork
    (finish (stop 143 150 false 139 0))
    (finish (stop 268 284 true 139 559098284059281046260005680086968830869764)))
    (finish (stop 142 149 false 139 0)))
    (finish (stop 141 147 false 139 0)))
    (finish (stop 140 146 false 139 0)))
    (finish (stop 139 142 false 139 0)))
    (finish (stop 138 141 false 139 0))))
    (finish (stop 268 270 true 139 132))) (fork
    (finish (stop 270 270 true 140 1040905819818992733421784997780348490219588))
    (finish (stop 137 137 false 139 0)))) (fork (fork
    (finish (stop 268 268 true 139 502799053695398431584237734395228180185124))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 268 268 true 139 461208835808725243553642890833681513971812))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork
    (finish (stop 274 271 true 142 3172914509315824156769681536247453848698900))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 272 270 true 141 1709928633057613414981856310065053724311636))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 268 267 true 139 686851521501121030555526719676851884654644))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 274 271 true 142 2887976448058004739413660293273416810627188))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 267 264 true 139 595945937942199626239635665327359580635148))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 270 true 140 1038033381245256010341583699969970249138252))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 140 931202376756684446383014126375484553953324))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 268 true 139 665379965525028994223664348958658836562028))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 141 1522820608145238860203523597079003489370140))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 803682351060833357706454693002833421140060))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 983346085058965405925346607230789716279356))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 784010573385842219819615095522793959194748))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 133 131 false 139 0))
    (finish (stop 265 262 true 139 130))) (fork
    (finish (stop 266 265 true 139 492214033343339352426160355316565194833986))
    (finish (stop 135 133 false 139 0)))) (fork (fork
    (finish (stop 269 266 true 140 910018770833429060673088663242453872017442))
    (finish (stop 136 134 false 139 0))) (fork
    (finish (stop 267 265 true 139 644183290611451822328417729173763401973858))
    (finish (stop 136 134 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 273 270 true 142 3099360527335166573903448118012974396866578))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 272 269 true 141 1487091850296779977853434982229643091771474))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 266 true 139 597839857938880382334033353136758262333490))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 272 269 true 141 1450948061814932189217354480404336289513586))
    (finish (stop 137 134 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 273 true 139 647798168073231056336561512831666979776522))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 273 true 139 138))) (fork
    (finish (stop 272 273 true 140 1132497152468035064356792911151059196444746))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 270 271 true 139 684820939422760098905364527973604184293418))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 274 275 true 141 1585121799937175704249656010668999111082090))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork (fork (fork
    (finish (stop 273 278 true 139 582024348698390855437412021970757335646234))
    (finish (stop 274 281 true 139 485004244796208593065386916964041687299610)))
    (finish (stop 143 147 false 139 0)))
    (finish (stop 142 145 false 139 0))) (fork
    (finish (stop 278 279 true 142 3232461051222997858090218369890969700008026))
    (finish (stop 141 142 false 139 0)))) (fork (fork
    (finish (stop 275 275 true 141 1408532942803075957886810724878064346464314))
    (finish (stop 140 141 false 139 0))) (fork
    (finish (stop 277 276 true 142 3102014056851275032932122921347999015633018))
    (finish (stop 140 141 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 268 271 true 139 602451149316657694164355608288787548639750))
    (finish (stop 138 141 false 139 0)))
    (finish (stop 269 269 true 139 134))) (fork
    (finish (stop 271 271 true 140 812222288516245317658782818105701527715910))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 273 271 true 141 1634548879455889229501532685979167196446758))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 273 271 true 141 1783769770552599285638708659310289857020006))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 277 273 true 143 5703315687422752100332044668962720901496854))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 1104579366518914281834148328232535126442070))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 269 266 true 139 544593990906356050640405568254259721404470))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 715273535267812650200013424821576780480630))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 274 true 140 1064591546097956911992457041568061552984078))
    (finish (stop 138 137 false 139 0)))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 272 true 141 1496249827187820273818957313666114467659854))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 275 273 true 142 3201422013778670437706365967535970887663662))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 275 273 true 142 2929248312713128484809387050591591369539694))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 740215172606861665057154593242356606042142))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 269 true 140 1060344190099839484615094917397640955035742))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 1074078024792184630586174055060096308740158))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 522673715590561479879743397015195972796542))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 133 132 false 139 0))
    (finish (stop 265 264 true 139 129))) (fork
    (finish (stop 270 267 true 141 1706369463200181066208706166411411050201153))
    (finish (stop 135 133 false 139 0)))) (fork (fork
    (finish (stop 267 265 true 139 524767885334006743542565770085252508680225))
    (finish (stop 136 133 false 139 0))) (fork
    (finish (stop 277 275 true 144 11233731249345171662515168618689986316730465))
    (finish (stop 136 133 false 139 0))))) (fork (fork (fork
    (finish (stop 268 265 true 139 582888277355453975225882903106732201869329))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 272 268 true 141 1525384421733142623468369979622606415855697))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 278 276 true 144 11166948680532465624365021942280013349912625))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 270 267 true 140 968523369936737961969138361174429150478449))
    (finish (stop 137 136 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 280 281 true 145 22308054456964438829901250612284224282857481))
    (finish (stop 138 141 false 139 0)))
    (finish (stop 269 271 true 139 137))) (fork
    (finish (stop 271 271 true 140 866303373908880697259276587175946022289481))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 1094327577791542407586010116797306100514857))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 271 270 true 140 779326768543257424930401847760087045636201))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 273 272 true 141 1637016987489507909650134285766086495305753))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 1050924289219572017564420684847336180940889))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 273 272 true 141 1825914051952493368939893562756350443782201))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 275 273 true 142 2891038989360293185584830664740302724530297))
    (finish (stop 138 137 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 139 142 false 139 0))
    (finish (stop 271 274 true 139 133))) (fork
    (finish (stop 274 276 true 140 895549164215004761310390281585376410730565))
    (finish (stop 141 145 false 139 0)))) (fork (fork
    (finish (stop 278 284 true 140 885558173666726293476398521814561016774693)) (fork
    (finish (stop 146 152 false 139 0))
    (finish (stop 285 293 true 143 5992106041663577462377516733960833682376613)))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 276 292 true 139 475942351836488996179514613432103976566885))
    (finish (stop 279 297 true 140 891093163984791061391943009127182008049765)))
    (finish (stop 150 166 false 139 0)))
    (finish (stop 149 164 false 139 0)))
    (finish (stop 148 158 false 139 0)))
    (finish (stop 147 156 false 139 0)))
    (finish (stop 146 153 false 139 0)))
    (finish (stop 145 151 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 277 284 true 142 3117712374566057081966936019800211855507477))
    (finish (stop 141 144 false 139 0)))
    (finish (stop 141 143 false 139 0))) (fork
    (finish (stop 274 274 true 140 920027609071433321430077080813201308778581))
    (finish (stop 141 143 false 139 0)))) (fork (fork
    (finish (stop 274 274 true 140 986187410404183055849049282154943957958709))
    (finish (stop 141 143 false 139 0))) (fork
    (finish (stop 272 272 true 139 468653889841862498804932678085402769227893))
    (finish (stop 141 143 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 276 279 true 142 3124092169664158556929909280577320556134413))
    (finish (stop 140 139 false 139 0)))
    (finish (stop 140 138 false 139 0))) (fork
    (finish (stop 271 273 true 139 646281025447266652308079496575119257501773))
    (finish (stop 140 138 false 139 0)))) (fork (fork
    (finish (stop 273 274 true 140 802936721789471772697454176264222605836333))
    (finish (stop 140 138 false 139 0))) (fork
    (finish (stop 279 279 true 143 5997591196742677394421531296367981371588717))
    (finish (stop 140 138 false 139 0))))) (fork (fork (fork
    (finish (stop 271 271 true 139 667520135090413507067581938129538157379613))
    (finish (stop 140 138 false 139 0))) (fork
    (finish (stop 273 273 true 140 1058481514170185794108160405352012398461021))
    (finish (stop 140 138 false 139 0)))) (fork (fork
    (finish (stop 273 273 true 140 1032648566326698064866068975920516989714493))
    (finish (stop 140 138 false 139 0))) (fork
    (finish (stop 273 273 true 140 827566716351722343142927045274060290261117))
    (finish (stop 140 138 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 138 139 false 139 0)) (fork (fork
    (finish (stop 278 283 true 143 5923635443359696771970425166172221025026179))
    (finish (stop 273 278 true 140 780137318807819031879160253960799562018435)))
    (finish (stop 140 144 false 139 0)))) (fork
    (finish (stop 270 270 true 139 652810853549233774420050779901288047968323))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 276 276 true 142 3049018967436453681432138795246512074915875))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 270 269 true 139 542326327493868490337048402447895344709731))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 140 714389875433180094847392627744887390863379))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 479329992526316205217152313264070214025299))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 139 628353428964565928395434186509517731135539))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 270 true 140 1054024631537606890577802846519902034985075))
    (finish (stop 139 139 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 273 276 true 141 1545505367309538937766698109629779525730315))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 271 true 139 139))) (fork
    (finish (stop 272 272 true 140 738642837836406219867872442930842654736459))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 139 635012396983991884241675117012764441182251))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 272 271 true 140 1035376393524241886453382998343581475799147))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 139 679229621566170856380460303005475342909467))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 478231361857519385260142883301253206507611))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 274 271 true 141 1419614597696879620992290957276652645646395))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 566229858556441603203055346766462303862907))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 269 272 true 139 472456313308553214279248750727756182411271))
    (finish (stop 139 142 false 139 0)))
    (finish (stop 270 270 true 139 135))) (fork
    (finish (stop 270 269 true 139 600823395477958234096618200608790533898311))
    (finish (stop 139 140 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 139 600768544483780001774341593821747490062375))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 276 274 true 142 3093866065775206688815361954105355696865383))
    (finish (stop 139 139 false 139 0))))) (fork (fork (fork
    (finish (stop 278 274 true 143 5996296085760404602181444097136657508073495))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 270 267 true 139 537091074385346212561477654326151879852119))
    (finish (stop 139 138 false 139 0)))) (fork (fork
    (finish (stop 270 267 true 139 492788649802395095465046994624469079687223))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 270 267 true 139 470950795818578833433310456685567204655223))
    (finish (stop 139 138 false 139 0)))))) (fork (fork (fork (fork
    (finish (stop 270 266 true 139 602530498625265971565209183133022655348751))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 632072985040102021557344829437190957170767))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 140 1124466355008792711887466867625360061628463))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 274 272 true 141 1706183763109560165300597704505247494307951))
    (finish (stop 139 137 false 139 0))))) (fork (fork (fork
    (finish (stop 270 266 true 139 500851898850525082832866839201349529239583))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 272 270 true 140 995446347616877534985312462668762584186975))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 270 266 true 139 584132634401906098666458147290965962915903))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 127))
    (finish (stop 139 137 false 139 0)))))))))).

Theorem result : confirms 445546581992395530695971504563591004024882 0 data=true.
Proof. vm_compute;reflexivity. Qed.
