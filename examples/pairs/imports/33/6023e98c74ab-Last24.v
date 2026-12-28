(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 155 155 144 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 264 262 true 139 545575476526061113175401706917346370650176))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 267 263 true 140 927505797479461851326685496620213109522464))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 273 270 true 143 5724572697467878513921202796242131251888224))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork
    (finish (stop 268 265 true 140 776429135000285273669449387329279903137808))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 266 263 true 139 465606184889124724994183167395925063630928))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 266 263 true 139 674344216981790602972748003588195368304688))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 268 265 true 140 1030141062909343522173467241260784803643504))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 266 269 true 139 545952027230994301502222386715090322440200))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 273 272 true 142 3118332039959002639757780094577895303807048))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 267 265 true 139 486626644792250303146630649222372979114024))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 269 267 true 140 976649522212219308600893729149511769522280))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 273 270 true 142 3154262406246999727349391252252377978241048))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 271 267 true 141 1532775511422052937114086673295685049122904))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 267 264 true 139 602609243434496306004910427521530210549816))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 269 266 true 140 865678341446867451050825001306418329944184))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 135 135 false 139 0))
    (finish (stop 267 266 true 139 132))) (fork (fork
    (finish (stop 275 276 true 142 2840699834619630353127397710025032294465604))
    (finish (stop 276 280 true 142 2898406057966592016393090857678207557300036)))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 141 1527965517645525938433947750622781211934756))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 272 271 true 141 1539503215000560352291213658976122648395876))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork
    (finish (stop 268 267 true 139 631414187644308604526472904276216610029588))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 267 true 139 587232785102074169802638357887631256191060))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 952296524881959910718347585308024436162612))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 272 270 true 141 1608259536660085412943774238374394509394036))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 267 264 true 139 461729247918863016615642819897709854851084))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 270 true 140 1105043133255319254730301334720084724154444))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 268 true 139 536059239079457017300965120737472904429612))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 268 true 139 635088521036085492625027715813695134105708))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 140 807516276354005529653115791081566086627356))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 267 true 139 495779932603488294312668394221862517735516))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 267 true 139 625299959665661232427783845124999068254268))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 272 270 true 141 1437352717874044069669294341791788925190268))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 133 131 false 139 0))
    (finish (stop 265 262 true 139 130))) (fork
    (finish (stop 268 266 true 140 908509632535794890507736388821988335943746))
    (finish (stop 135 133 false 139 0)))) (fork (fork
    (finish (stop 267 265 true 139 690671544805985306610085220130949223677986))
    (finish (stop 136 134 false 139 0))) (fork
    (finish (stop 267 265 true 139 453238398893438588110333518527732102725730))
    (finish (stop 136 134 false 139 0))))) (fork (fork (fork
    (finish (stop 272 269 true 141 1729343960789024822285520131546012161409042))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 266 true 139 509972427187607591489231624165135222833234))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 708773008757577323252602649875525645893682))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 266 true 139 464379092607418209357674034579541181071474))
    (finish (stop 137 134 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 273 276 true 141 1811273796174137810665622542204420331479050))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 273 true 139 138))) (fork
    (finish (stop 272 273 true 140 1038582928713001674866033584784679318323274))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 272 272 true 140 930914823022320920479566683566431660933162))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 270 271 true 139 448512887250856165876620826336416749322346))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 275 277 true 140 811660916960572357667858885771110589136922)) (fork (fork (fork
    (finish (stop 145 149 false 139 0))
    (finish (stop 276 284 true 140 901686885078448983705244503930362506280090)))
    (finish (stop 144 148 false 139 0)))
    (finish (stop 143 146 false 139 0)))) (fork
    (finish (stop 274 276 true 140 754125300046659564058414401579800537858138))
    (finish (stop 141 142 false 139 0)))) (fork (fork
    (finish (stop 271 271 true 139 456979514581623270723589474438255837446202))
    (finish (stop 140 141 false 139 0))) (fork
    (finish (stop 273 272 true 140 905151096009696312812576455768503442473082))
    (finish (stop 140 141 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 137 138 false 139 0)) (fork (fork (fork (fork (fork (fork
    (finish (stop 271 284 true 140 849344787834662404804583020149693455794310))
    (finish (stop 274 287 true 141 1765576386206026693815473524433382924902534)))
    (finish (stop 143 154 false 139 0)))
    (finish (stop 142 152 false 139 0)))
    (finish (stop 141 147 false 139 0)))
    (finish (stop 140 145 false 139 0)))
    (finish (stop 139 142 false 139 0)))) (fork
    (finish (stop 271 271 true 140 881767187580564780124121012886900662337606))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 715970424610098961382476792468040172175398))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 273 271 true 141 1736872287202685903208419300224364221300838))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 269 266 true 139 584590498714817166174554662804237181779990))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 266 true 139 673037177108595701517260449964281632391254))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 273 270 true 141 1668599003031269940628137282335888258367542))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 813444998124503396909196999065641909485686))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 274 true 140 981009504759504520549474093997936375758862))
    (finish (stop 138 137 false 139 0)))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 271 true 140 805066042069136512397582331887252865548366))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 273 271 true 141 1663558504555514242689883728818930523832366))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 610212683708968684521569418584078625538158))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 808132359657083811885245513628617745104926))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 279 276 true 144 11351422119643768762183619640305244174286942))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 269 265 true 139 516648402737521116356060281140191829164094))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 277 273 true 143 5836523157427936525323801266669688362893438))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 132 129 false 139 0))
    (finish (stop 264 260 true 139 129))) (fork
    (finish (stop 265 263 true 139 450351440544344233902233061759872894238785))
    (finish (stop 134 131 false 139 0)))) (fork (fork
    (finish (stop 266 263 true 139 580124319019334189389883570645895066157089))
    (finish (stop 135 132 false 139 0))) (fork
    (finish (stop 276 272 true 144 11281472096217851592370209581997947824898145))
    (finish (stop 135 132 false 139 0))))) (fork (fork (fork
    (finish (stop 271 267 true 141 1828920146994108799536798464528072566636561))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 267 264 true 139 640260061790820951585356828412354781773905))
    (finish (stop 136 132 false 139 0)))) (fork (fork
    (finish (stop 267 264 true 139 498485271380836590623277335011191806754865))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 267 264 true 139 624014057989203466029929647290969443270769))
    (finish (stop 136 132 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 267 270 true 139 593510074118154700187773890913525779972105))
    (finish (stop 137 140 false 139 0)))
    (finish (stop 268 268 true 139 137))) (fork
    (finish (stop 270 269 true 140 1086020423747139753067927686377092828627017))
    (finish (stop 137 138 false 139 0)))) (fork (fork
    (finish (stop 272 269 true 141 1531778935010850882722238588833767100514345))
    (finish (stop 137 137 false 139 0))) (fork
    (finish (stop 270 268 true 140 1111210262988516858475660151427576681726057))
    (finish (stop 137 137 false 139 0))))) (fork (fork (fork
    (finish (stop 270 267 true 140 837120860596112174032913804329851390263321))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 268 265 true 139 523996477925586377466987264330300374646873))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 270 267 true 140 847919031789053304535155733194815987253305))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 270 267 true 140 1105237127759208129329040724938383150809209))
    (finish (stop 137 136 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 136 136 false 139 0))
    (finish (stop 268 267 true 139 133))) (fork
    (finish (stop 270 271 true 139 475666400976108786353816868383719149273157)) (fork
    (finish (stop 140 141 false 139 0))
    (finish (stop 271 274 true 139 690232298394178057265825358153379282050501))))) (fork (fork
    (finish (stop 269 269 true 139 565412476255941921262664078765771318100005))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 275 273 true 142 3115553873720520873716670101266489659097189))
    (finish (stop 138 137 false 139 0))))) (fork (fork (fork
    (finish (stop 269 268 true 139 678861489794462824319687954878232270995477))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 269 true 140 849879381637819912601730398067816772141141))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 273 271 true 141 1623562597201070386134931589930050083881013))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 269 true 140 914253649324831416710221726517303242129525))
    (finish (stop 138 136 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 268 265 true 139 523014137966340903895779211065428160413709))
    (finish (stop 138 136 false 139 0)))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 270 true 139 614988067778300764625399649339787735728205))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 1035264268551342430180273704058113960706093))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 271 270 true 140 984283361668761817016222349584643055943789))
    (finish (stop 138 135 false 139 0))))) (fork (fork (fork
    (finish (stop 273 271 true 141 1510192609766278041472413593346529032142877))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 273 271 true 141 1439615655652028978220635404857468715532381))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 273 271 true 141 1773135984041620709786131175033484234195005))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 273 271 true 141 1698689575669324809609166040299386911588477))
    (finish (stop 138 135 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 134 132 false 139 0))
    (finish (stop 266 263 true 139 131))) (fork
    (finish (stop 267 266 true 139 469597494707885916920714336985995433476163))
    (finish (stop 136 134 false 139 0)))) (fork (fork
    (finish (stop 270 267 true 140 975680690492829162569761838419008592805923))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 266 true 139 484066079138521488666013545813720092901475))
    (finish (stop 137 135 false 139 0))))) (fork (fork (fork
    (finish (stop 269 267 true 139 624760458964335380739901666371672242913299))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 271 269 true 140 1036362964987424834795529889104500986216531))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 139 628354390008248299385441679782646130933811))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 267 true 139 537412195607824627078500809699584433455219))
    (finish (stop 138 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 273 true 139 566799409515961892899274815118307529506827))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 271 true 139 139))) (fork
    (finish (stop 272 272 true 140 1030905110385782320282789566704895899205707))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 139 482377589568568754210830113941151836799019))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 278 276 true 143 5764872700773395629782520620356160471433323))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 139 464012497737693432675784813169869638860827))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 280 277 true 144 11557954702509380363235802272673254342656091))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 1092146055895405427908988064125588433010747))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 669675698100406896095921227425719840145531))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 138 139 false 139 0))
    (finish (stop 270 270 true 139 135))) (fork
    (finish (stop 271 273 true 139 456877524426854456376364680023081616408647))
    (finish (stop 140 141 false 139 0)))) (fork (fork
    (finish (stop 274 274 true 140 941932729786220302240958683778400380780583))
    (finish (stop 141 142 false 139 0))) (fork
    (finish (stop 278 277 true 142 3206119136690402753873271903256852001980519))
    (finish (stop 141 142 false 139 0))))) (fork (fork (fork
    (finish (stop 277 279 true 140 906952231060999008516934984586596589764631))
    (finish (stop 144 147 false 139 0))) (fork
    (finish (stop 278 280 true 140 1012036111792449514290018937055468515754071)) (fork (fork (fork (fork (fork
    (finish (stop 150 157 false 139 0))
    (finish (stop 277 290 true 139 472217174114682767235559750850241051332823)))
    (finish (stop 149 156 false 139 0)))
    (finish (stop 148 154 false 139 0)))
    (finish (stop 147 153 false 139 0)))
    (finish (stop 146 150 false 139 0))))) (fork (fork
    (finish (stop 274 275 true 139 566738591522796969857226245294772080082999))
    (finish (stop 143 146 false 139 0))) (fork
    (finish (stop 276 277 true 140 967369600036396654991457856646105811386487))
    (finish (stop 143 146 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 279 290 true 140 941286900860545314960046886119544310408207))
    (finish (stop 147 157 false 139 0))) (fork (fork (fork (fork (fork (fork
    (finish (stop 278 297 true 139 522673715590561479879743397015195972796559))
    (finish (stop 281 301 true 140 891093163984791061391943009127182008049807)))
    (finish (stop 152 170 false 139 0)))
    (finish (stop 151 168 false 139 0)))
    (finish (stop 150 163 false 139 0)))
    (finish (stop 149 161 false 139 0)))
    (finish (stop 148 158 false 139 0)))) (fork
    (finish (stop 281 287 true 141 1572703064805355712093933539972309233696847))
    (finish (stop 146 152 false 139 0)))) (fork (fork
    (finish (stop 276 280 true 139 663349673074363747491064707398851448799279))
    (finish (stop 145 150 false 139 0))) (fork
    (finish (stop 276 280 true 139 598843526661583655249586473211691718934639))
    (finish (stop 145 150 false 139 0))))) (fork (fork (fork
    (finish (stop 276 279 true 139 520797894598515380149062070910268664184863))
    (finish (stop 145 149 false 139 0))) (fork
    (finish (stop 284 286 true 143 5840141777940573340742360033608356314742879))
    (finish (stop 145 149 false 139 0)))) (fork (fork
    (finish (stop 277 281 true 139 636557070138559653057904763154071023517759))
    (finish (stop 146 150 false 139 0))) (fork
    (finish (stop 282 286 true 141 1780017061363429102376912571475579514126463)) (fork
    (finish (stop 148 154 false 139 0))
    (finish (stop 279 287 true 139 696898287454081973172991196020261297061887))))))))))).

Theorem result : confirms 445546581992395530695971504563591004024903 0 data=true.
Proof. vm_compute;reflexivity. Qed.
