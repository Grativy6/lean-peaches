(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 150 150 145 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 264 262 true 139 659461471950193355739172660133214419943488))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 271 266 true 142 2937494309894773114542130160613772073369632))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 265 262 true 139 488244767607151405770721543398839858233440))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork
    (finish (stop 268 265 true 140 1017861492567688812337814203977442352168976))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 266 263 true 139 562190195966497144022938583032975983640656))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 274 272 true 143 5835910644963535721983733054452823022895152))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 266 263 true 139 678533673464317575472952197675428056399984))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 266 269 true 139 527449825310630002364651970152491065249800))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 267 266 true 139 670953275443258559107474443419539946340424))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 267 265 true 139 653521835102623798570890696596564186497064))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 269 267 true 140 704643491293646336571296538540661696102504))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 267 264 true 139 648121075318785179807340594099326843617304))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 271 267 true 141 1812350065007276840642366622616851247530072))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 267 264 true 139 610053021412006241651628442922699603312696))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 271 267 true 141 1758579272247409979178719971207378116804728))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 136 139 false 139 0)) (fork (fork (fork
    (finish (stop 140 146 false 139 0))
    (finish (stop 268 278 true 139 569392809422527426725384601470703056935172)))
    (finish (stop 139 142 false 139 0)))
    (finish (stop 138 141 false 139 0))))
    (finish (stop 268 270 true 139 132))) (fork
    (finish (stop 268 269 true 139 474636427076208454952039856673406295474244))
    (finish (stop 137 137 false 139 0)))) (fork (fork
    (finish (stop 278 277 true 144 11327288712631623291090202449404088973000740))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 280 279 true 145 22670244586124607499588454397476425057697892))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork
    (finish (stop 274 271 true 142 3190203255673631889430553393830280906670100))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 267 true 139 655460083897582785500660795829759969853524))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 141 1468113435253826095296448106249721726631988))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 267 true 139 512805526949854264439305533399674694664308))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 272 true 140 753432345196697185096377768276303200059404))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 270 true 140 1079011176291415961058930823959072695386188))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 268 true 139 504475191724012563148151089190788143251500))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 269 true 140 769894836684604305707313116446146839969900))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 268 267 true 139 475069779505538239592164418287358122655772))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 1019643625430577931184240474228513948303452))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 833954812276053228298128908831240650489916))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 274 271 true 142 3223154579475129125925084281593708498911356))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 136 137 false 139 0))
    (finish (stop 268 269 true 139 130))) (fork
    (finish (stop 278 280 true 143 5575787796621301370795070432202976242171970)) (fork
    (finish (stop 140 143 false 139 0))
    (finish (stop 273 275 true 140 894791486355702760626277870091004963432898))))) (fork (fork
    (finish (stop 273 271 true 141 1784230793057118261526961793023512613486626))
    (finish (stop 138 139 false 139 0))) (fork
    (finish (stop 271 270 true 140 758247821010242965620177350792134172606562))
    (finish (stop 138 139 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 962161207326002782646396205477594384039954))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 563847582413022043263583440693446708297810))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 139 651355777450748689840462283664322256175154))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 279 278 true 144 11200819460161340697976304421875940390338674))
    (finish (stop 138 138 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 278 281 true 144 11290050146681681720462434843759667352649738))
    (finish (stop 138 142 false 139 0)))
    (finish (stop 269 270 true 139 138))) (fork
    (finish (stop 269 269 true 139 631821491737089010423823503854127514910794))
    (finish (stop 138 140 false 139 0)))) (fork (fork
    (finish (stop 269 268 true 139 600550832633485501837704033012265106014250))
    (finish (stop 138 139 false 139 0))) (fork
    (finish (stop 271 270 true 140 980643104648805351783791160974182797279338))
    (finish (stop 138 139 false 139 0))))) (fork (fork (fork
    (finish (stop 269 267 true 139 485483057727934414468142654433240480219162))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 271 269 true 140 1064891627535587378145613427038752614645850))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 738551938578230995294970609390852293787706))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 273 270 true 141 1459130789356984131330950316667422090723450))
    (finish (stop 138 138 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 274 277 true 142 2798602811645317078787815219465908916616198))
    (finish (stop 138 141 false 139 0)))
    (finish (stop 269 269 true 139 134))) (fork
    (finish (stop 269 268 true 139 674001299122939585164149000450664799666246))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 277 274 true 143 5641200198339333899796977459425955914186790))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 271 270 true 140 873583395337518667652502283686810098860134))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 1029524530538687211508339354838439282343958))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 266 true 139 509722160768754771780875801343184154394710))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 273 270 true 141 1753960448670354573006827810058394360873014))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 266 true 139 573035505894860372472322838915097668092022))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 274 true 140 945415978492374139601071718641234049499150))
    (finish (stop 138 137 false 139 0)))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 666662164235142805049567313694395165835342))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 1052610664221641492369535120968113417355310))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 679732637116515569590311431643800927207534))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 273 270 true 141 1591425075398173841381799461894801948934174))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 270 true 141 1644921117692418809902767424146314803282014))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 269 265 true 139 514250302030220950955497551994454760489022))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 269 true 140 1045347431181122959759486794030391945592958))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 132 129 false 139 0))
    (finish (stop 264 260 true 139 129))) (fork
    (finish (stop 269 266 true 141 1558858204460806003326787512088386263318593))
    (finish (stop 134 131 false 139 0)))) (fork (fork
    (finish (stop 278 274 true 145 22559621502745058811346077774449870838431777))
    (finish (stop 135 132 false 139 0))) (fork
    (finish (stop 266 263 true 139 501300896711577542004386418498094044807265))
    (finish (stop 135 132 false 139 0))))) (fork (fork (fork
    (finish (stop 269 266 true 140 1023710453347347646763428745294698475683857))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 269 266 true 140 707970711105142638135799495752157736468561))
    (finish (stop 136 132 false 139 0)))) (fork (fork
    (finish (stop 269 266 true 140 1040922903002610631857939266324872959098929))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 269 266 true 140 1001036286713637004220365481868886378807409))
    (finish (stop 136 132 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 277 279 true 144 11442935985933753527671142658911127965585417))
    (finish (stop 137 140 false 139 0)))
    (finish (stop 268 268 true 139 137))) (fork
    (finish (stop 274 273 true 142 3053484557191095939750284251937149561077833))
    (finish (stop 137 138 false 139 0)))) (fork (fork
    (finish (stop 268 266 true 139 472744314609025051006732334149667536240681))
    (finish (stop 137 137 false 139 0))) (fork
    (finish (stop 268 266 true 139 503848150254883794322153975328239888892009))
    (finish (stop 137 137 false 139 0))))) (fork (fork (fork
    (finish (stop 272 268 true 141 1584815235220272064606248023353714355994649))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 276 272 true 143 5617803453780485060584578933999711213846617))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 270 267 true 140 1064965180743329167996252916186545693655097))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 270 267 true 140 1083459056276268067667384750062749985276025))
    (finish (stop 137 136 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 137 140 false 139 0)) (fork
    (finish (stop 139 142 false 139 0))
    (finish (stop 271 276 true 140 1065285563334219969931824973266741131026181))))
    (finish (stop 269 271 true 139 133))) (fork
    (finish (stop 273 273 true 141 1621394968856147548485158839192784046391365))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 776470758354012676225001039601261325844517))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 269 true 139 543994296393444467146463364124509720281189))
    (finish (stop 138 137 false 139 0))))) (fork (fork (fork
    (finish (stop 275 272 true 142 3145862702725368321058068601567062890905621))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 269 true 140 1022998849895112595610957873254641799528533))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 900691868817121767072321736065478872268853))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 269 true 140 919102673053454789814574814673205939142773))
    (finish (stop 138 136 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 273 true 140 1031832226371885807815597712076482112192525))
    (finish (stop 138 136 false 139 0)))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 270 true 139 597075472289096452900437149893358235156557))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 1061380169973999291010797025913266696618029))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 271 270 true 140 974772735358920743945595610068337190502509))
    (finish (stop 138 135 false 139 0))))) (fork (fork (fork
    (finish (stop 277 275 true 143 5833774811497662969187911934913702468255773))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 268 true 139 656124823890199842133860694608192850624605))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 768136300812072540205293200712902517981245))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 268 true 139 609786001522321726526367296517728634929277))
    (finish (stop 138 135 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 137 138 false 139 0))
    (finish (stop 269 270 true 139 131))) (fork
    (finish (stop 270 270 true 139 453428482506707996099128383743669647179843))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 273 275 true 139 680608902876170537762385028280473371017251)) (fork (fork (fork (fork (fork (fork
    (finish (stop 148 157 false 139 0))
    (finish (stop 276 291 true 140 891093163984791061391943009127182008049827)))
    (finish (stop 147 156 false 139 0)))
    (finish (stop 146 151 false 139 0)))
    (finish (stop 145 150 false 139 0)))
    (finish (stop 144 148 false 139 0)))
    (finish (stop 143 147 false 139 0)))) (fork
    (finish (stop 274 274 true 140 765720873043856378466533718221108654637155))
    (finish (stop 141 143 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 276 281 true 142 2915681886709521387663101160609624933531667))
    (finish (stop 140 141 false 139 0)))
    (finish (stop 140 140 false 139 0))) (fork
    (finish (stop 273 272 true 140 1074513639853272184931639399645989994233939))
    (finish (stop 140 140 false 139 0)))) (fork (fork
    (finish (stop 273 272 true 140 802941220725826551912939084796907594186803))
    (finish (stop 140 140 false 139 0))) (fork
    (finish (stop 271 271 true 139 678225292569295474990438514437443016458355))
    (finish (stop 140 140 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 278 281 true 143 5880935549748474914471183287401943876116491))
    (finish (stop 140 144 false 139 0)))
    (finish (stop 271 274 true 139 139))) (fork
    (finish (stop 271 273 true 139 578735531437874196461997570515240306606155))
    (finish (stop 140 142 false 139 0)))) (fork (fork
    (finish (stop 271 272 true 139 662915501559261000631710962950813591273515))
    (finish (stop 140 141 false 139 0))) (fork
    (finish (stop 273 273 true 140 719762587439827520774535750727967306678379))
    (finish (stop 140 141 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 282 280 true 145 22614830147971643282915074709400910424965147))
    (finish (stop 140 141 false 139 0)))
    (finish (stop 140 140 false 139 0))) (fork
    (finish (stop 277 276 true 142 2962569873307686712706180053077051769356379))
    (finish (stop 140 140 false 139 0)))) (fork (fork
    (finish (stop 273 272 true 140 848954963822347634577938793162722487828539))
    (finish (stop 140 140 false 139 0))) (fork
    (finish (stop 275 275 true 141 1513575968064334285485090253856505004556411))
    (finish (stop 140 140 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 140 144 false 139 0)) (fork (fork (fork (fork (fork
    (finish (stop 146 154 false 139 0))
    (finish (stop 272 287 true 139 529854871226204346219146548326886783869191)))
    (finish (stop 145 153 false 139 0)))
    (finish (stop 144 151 false 139 0)))
    (finish (stop 143 150 false 139 0)))
    (finish (stop 142 146 false 139 0))))
    (finish (stop 272 275 true 139 135))) (fork
    (finish (stop 272 274 true 139 552391793358285956003585235099714551021639))
    (finish (stop 141 143 false 139 0)))) (fork (fork
    (finish (stop 272 273 true 139 637903873314860958471503965285160123891751))
    (finish (stop 141 142 false 139 0))) (fork
    (finish (stop 278 277 true 142 2944728935508827302723331769912059752349799))
    (finish (stop 141 142 false 139 0))))) (fork (fork (fork
    (finish (stop 272 272 true 139 464539499133961760048406247840680689795095))
    (finish (stop 141 141 false 139 0))) (fork
    (finish (stop 282 283 true 144 11197428950817126007290663490847448852594775))
    (finish (stop 141 141 false 139 0)))) (fork (fork
    (finish (stop 272 272 true 139 669670326161914932352297590050166216327223))
    (finish (stop 141 141 false 139 0))) (fork
    (finish (stop 276 275 true 141 1531610933511144024048649108050388719763575))
    (finish (stop 141 141 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 274 279 true 140 717071372743860467617675569673156267442191))
    (finish (stop 142 142 false 139 0)))
    (finish (stop 142 141 false 139 0))) (fork
    (finish (stop 275 278 true 140 773978779750144146916934321369024760381519))
    (finish (stop 142 141 false 139 0)))) (fork (fork
    (finish (stop 275 277 true 140 718024044649246062909381328166700930039855))
    (finish (stop 142 141 false 139 0))) (fork
    (finish (stop 273 275 true 139 505688507953422878626810324447168659718255))
    (finish (stop 142 141 false 139 0))))) (fork (fork (fork
    (finish (stop 274 275 true 139 619412306712811065228219061318104247173151))
    (finish (stop 143 146 false 139 0))) (fork
    (finish (stop 284 284 true 144 11268027309328547522502253621487810790817887))
    (finish (stop 143 146 false 139 0)))) (fork (fork
    (finish (stop 275 278 true 139 636020658853416413991204252668926636326975))
    (finish (stop 144 147 false 139 0))) (fork
    (finish (stop 280 283 true 141 1551687593159479393392988209888863044239487)) (fork
    (finish (stop 146 150 false 139 0))
    (finish (stop 277 282 true 139 696898287454081973172991196020261297061887))))))))))).

Theorem result : confirms 445546581992395530695971504563591004024913 0 data=true.
Proof. vm_compute;reflexivity. Qed.
