(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 151 151 148 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 264 262 true 139 547851656671377328170596578534305688453184))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 265 262 true 139 454228105763171814806125116359256976654368))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 267 263 true 140 1006987542415280251749425097804438627680352))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork
    (finish (stop 268 265 true 140 999277756208411465538850711556775901921296))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 270 266 true 141 1789016518173651665143092289192131194519632))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 268 265 true 140 761615218088106657808219744118395111473200))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 272 271 true 142 3023924570554902795230770064170649332482160))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 268 271 true 140 1007725253228948640272274722092145964148744))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 269 268 true 140 704241126479464155132108307434033326850120))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 140 739402263660995261149057740359467234492456))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 281 279 true 146 44802457551203057742766807182632678712148072))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 269 266 true 140 1103510308290244860163760343849829161500696))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 269 266 true 140 854951474408749703601426383614632938963032))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 269 266 true 140 1083412159984307969269358077258818140504120))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 269 266 true 140 698939981655607603953771443664851906330744))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 136 138 false 139 0)) (fork
    (finish (stop 268 272 true 139 132))
    (finish (stop 273 275 true 141 1783040117168419639493857148616432824652676)))) (fork
    (finish (stop 268 269 true 139 554961771904754555606045233042688770572356))
    (finish (stop 137 137 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 140 724565347140571177349498298314156578701348))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 272 271 true 141 1412708435568593373421904537010158274871396))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 140 971616167218038484172776281271427135438868))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 272 270 true 141 1440219877132639552298586078908962087895124))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 268 267 true 139 592704652597814496429484187300640057196596))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 267 true 139 660530609489406674890343034850991069462644))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 272 true 140 907042473486913362290358249582926188052492))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 269 true 139 475382963978956277516377738824679522566220))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 140 1066519025126901280489459135207986398494764))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 269 true 140 1021399727302062969164283580080616187625580))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 276 274 true 143 5994632278570645828309083620251660097421340))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 267 true 139 618950539371962695797225926226581469003868))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 274 271 true 142 3204585261256739801500380390461336255987772))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 1132459717112883206406110693532924607725692))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 135 135 false 139 0))
    (finish (stop 267 267 true 139 130))) (fork
    (finish (stop 270 270 true 140 1071624291686347062944071063182158730362946))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 277 278 true 142 2936206315383815089497571252858284436095010)) (fork (fork
    (finish (stop 142 146 false 139 0))
    (finish (stop 272 277 true 139 696336589308167805030602647894462644560546)))
    (finish (stop 141 143 false 139 0)))) (fork
    (finish (stop 270 271 true 139 670746335190431501338328192222573103153250))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 273 270 true 141 1740006636898740185543313126176537966542866))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 674448581564261253644079560510221552975954))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 861454847779913945025554570448311521640498))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 550842715277235417058320876236657035051122))
    (finish (stop 138 138 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 272 275 true 141 1600654344286605601128532129052367033581578))
    (finish (stop 138 142 false 139 0)))
    (finish (stop 269 270 true 139 138))) (fork
    (finish (stop 271 271 true 140 937060205532904126287251148096445819650122))
    (finish (stop 138 140 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 865908790491151893130341399961625799163946))
    (finish (stop 138 139 false 139 0))) (fork
    (finish (stop 275 274 true 142 3137024676109003668665778351996664278941802))
    (finish (stop 138 139 false 139 0))))) (fork (fork (fork
    (finish (stop 269 267 true 139 584447873245955182183326291224492414861338))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 271 269 true 140 860145595472116429737079198690433424162906))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 273 270 true 141 1462144554172521488579152693423329079459898))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 588007930039381664864711321642095469396090))
    (finish (stop 138 138 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 270 274 true 140 930141700248744832865336360606427171626502))
    (finish (stop 138 141 false 139 0)))
    (finish (stop 269 269 true 139 134))) (fork
    (finish (stop 273 272 true 141 1747848614409283801306044659009910562881606))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 139 458393841843271687993507324688771022061606))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 271 270 true 140 1136980657776054768624513639482521039143014))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 269 266 true 139 565155431131853986361414213649496153260054))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 266 true 139 643302673105807245943686989978888055029846))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 273 270 true 141 1775612554346254090380441148747254020964406))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 273 270 true 141 1734249083012562879041088686776006689685622))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork
    (finish (stop 269 265 true 139 575922722927857890421970781772893006331918))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 689173150130804718618521969599734299492430))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 871365739669977796393919644892870232506414))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 270 true 140 704654332809486957291384910216997107662958))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 780832537622572386841911666518289425629214))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 277 273 true 143 5669206396170739959702509858227981614317662))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 273 270 true 141 1711409875501069303014021341248928866107454))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 275 272 true 142 3136042293543368879278460382091175836778622))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 132 129 false 139 0))
    (finish (stop 264 260 true 139 129))) (fork
    (finish (stop 275 272 true 144 11381497386658593340874488171730054489833537))
    (finish (stop 134 131 false 139 0)))) (fork (fork
    (finish (stop 268 264 true 140 1059646120568675148055943651409034456596513))
    (finish (stop 135 132 false 139 0))) (fork
    (finish (stop 266 263 true 139 538765295999713040967493602674628418863201))
    (finish (stop 135 132 false 139 0))))) (fork (fork (fork
    (finish (stop 267 264 true 139 492779664153876182286125907112435802701841))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 267 264 true 139 493291368374275268330199935579721029386321))
    (finish (stop 136 132 false 139 0)))) (fork (fork
    (finish (stop 271 267 true 141 1738071529326091255615808227631739877457969))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 267 264 true 139 512257885015590879099669164890839192698993))
    (finish (stop 136 132 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 267 270 true 139 677875107949345759030828426556437851211785))
    (finish (stop 137 140 false 139 0)))
    (finish (stop 268 268 true 139 137))) (fork
    (finish (stop 268 267 true 139 572825825187698117603065016588045100515401))
    (finish (stop 137 138 false 139 0)))) (fork (fork
    (finish (stop 274 272 true 142 3040731133071319344881401483060076211077161))
    (finish (stop 137 137 false 139 0))) (fork
    (finish (stop 270 268 true 140 951053876771603817343292249213775479046249))
    (finish (stop 137 137 false 139 0))))) (fork (fork (fork
    (finish (stop 268 265 true 139 574828567652817812374038789513795489234969))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 274 271 true 142 2809827417684769115947144123336523161534553))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 270 267 true 140 1067126026630070897134315599699172940316729))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 268 265 true 139 592771883176274803353198566146140224356473))
    (finish (stop 137 136 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 137 139 false 139 0)) (fork (fork (fork (fork
    (finish (stop 283 291 true 146 45037051826720047516304556042809386322624645))
    (finish (stop 274 282 true 141 1567203018013857689070352543353321799383173)))
    (finish (stop 141 149 false 139 0)))
    (finish (stop 140 144 false 139 0)))
    (finish (stop 139 142 false 139 0)))) (fork
    (finish (stop 269 270 true 139 635666462437509596041463332947532282069061))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 269 269 true 139 664496612212109566121940177618515957645349))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 283 281 true 146 44820439441640416645639200651659397180686437))
    (finish (stop 138 137 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 775222431193513844625465216081435947958293))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 268 true 139 685138905572241250847211327634651641544789))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 706678694842241655449588988649005169770549))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 275 272 true 142 3144506817420527223557111825451041071038581))
    (finish (stop 138 136 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 273 true 140 1078118589413486693129504884461033642721293))
    (finish (stop 138 136 false 139 0)))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 270 true 139 596242364313721607879938020195395203760205))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 269 269 true 139 518423494007555806053913994783116494897197))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 269 true 139 485600549867123337497551540248681952313453))
    (finish (stop 138 135 false 139 0))))) (fork (fork (fork
    (finish (stop 269 268 true 139 689782619848778113472707831470179708043293))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 271 269 true 140 1115726750537106686149737332426443386257501))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 719250338238227166796397575077504707723325))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 268 true 139 609786001522321726526367296517728634929277))
    (finish (stop 138 135 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 136 136 false 139 0))
    (finish (stop 268 268 true 139 131))) (fork
    (finish (stop 271 271 true 140 1008970493719229143582849641768811789025347))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 288 286 true 148 178705127496066979620186608518792797889757219))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 272 271 true 140 1038198193820425088512343189956585089663075))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 272 272 true 139 454406052250646472710298322979929874497555))
    (finish (stop 141 142 false 139 0))) (fork
    (finish (stop 276 279 true 141 1651324090850458624600630773503012569612371))
    (finish (stop 141 142 false 139 0)))) (fork (fork
    (finish (stop 275 279 true 140 815373770145868497473541476662842738343987))
    (finish (stop 142 143 false 139 0))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 274 287 true 139 654961507647847974820810080403159471095923))
    (finish (stop 277 293 true 140 891093163984791061391943009127182008049779)))
    (finish (stop 148 162 false 139 0)))
    (finish (stop 147 160 false 139 0)))
    (finish (stop 146 153 false 139 0)))
    (finish (stop 145 151 false 139 0)))
    (finish (stop 144 148 false 139 0)))
    (finish (stop 143 146 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 274 true 139 491296414675195161730088231899247450726411))
    (finish (stop 140 144 false 139 0)))
    (finish (stop 271 274 true 139 139))) (fork
    (finish (stop 277 278 true 142 2897338510607219266115365914354942637768779))
    (finish (stop 140 142 false 139 0)))) (fork (fork
    (finish (stop 273 273 true 140 1000480230342329288579234104141041392156715))
    (finish (stop 140 141 false 139 0))) (fork
    (finish (stop 273 273 true 140 805918203059996442500258163342833824563307))
    (finish (stop 140 141 false 139 0))))) (fork (fork (fork
    (finish (stop 271 271 true 139 531826408622754379866718728396148133855259))
    (finish (stop 140 140 false 139 0))) (fork
    (finish (stop 273 272 true 140 778453886583405348369272525995516276768859))
    (finish (stop 140 140 false 139 0)))) (fork (fork
    (finish (stop 273 272 true 140 697780820356968706251931220822585488965691))
    (finish (stop 140 140 false 139 0))) (fork
    (finish (stop 271 271 true 139 577118894297911634033883334204278886629499))
    (finish (stop 140 140 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 140 143 false 139 0)) (fork (fork
    (finish (stop 274 280 true 140 1045347431181122959759486794030391945592967))
    (finish (stop 273 280 true 139 598086651488739300729328386883404077671047)))
    (finish (stop 142 146 false 139 0)))) (fork
    (finish (stop 276 277 true 141 1574675885761737029017926980373664550092871))
    (finish (stop 141 143 false 139 0)))) (fork (fork
    (finish (stop 272 273 true 139 450210251120713892125177979593737497477159))
    (finish (stop 141 142 false 139 0))) (fork
    (finish (stop 272 273 true 139 452175757372668657600227718824702802657383))
    (finish (stop 141 142 false 139 0))))) (fork (fork (fork
    (finish (stop 272 272 true 139 534409264581949539601647850792731996586007))
    (finish (stop 141 141 false 139 0))) (fork
    (finish (stop 274 273 true 140 849936179768507488559868071950335577423959))
    (finish (stop 141 141 false 139 0)))) (fork (fork
    (finish (stop 276 275 true 141 1580784759875364447225255280073438046191671))
    (finish (stop 141 141 false 139 0))) (fork
    (finish (stop 274 273 true 140 1020038930141378161539398307602654184865911))
    (finish (stop 141 141 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 272 278 true 139 603714749363367692286732126373865990357007))
    (finish (stop 142 142 false 139 0)))
    (finish (stop 142 141 false 139 0))) (fork
    (finish (stop 273 276 true 139 538938391893126269541250228651910309609551))
    (finish (stop 142 141 false 139 0)))) (fork (fork
    (finish (stop 275 277 true 140 956555881552351839488128239331225070731311))
    (finish (stop 142 141 false 139 0))) (fork
    (finish (stop 275 277 true 140 1087635324485524800225564398870268292890735))
    (finish (stop 142 141 false 139 0))))) (fork (fork (fork
    (finish (stop 274 275 true 139 624240087039861673608421438099176296546335))
    (finish (stop 143 146 false 139 0))) (fork
    (finish (stop 274 275 true 139 529885093262276876146298592372925958979679))
    (finish (stop 143 146 false 139 0)))) (fork (fork
    (finish (stop 277 279 true 140 830938744615289071186301507195810965618751))
    (finish (stop 144 147 false 139 0))) (fork
    (finish (stop 278 280 true 140 713231841066287019419233177176986171211903)) (fork
    (finish (stop 146 150 false 139 0))
    (finish (stop 277 282 true 139 696898287454081973172991196020261297061887))))))))))).

Theorem result : confirms 445546581992395530695971504563591004024889 0 data=true.
Proof. vm_compute;reflexivity. Qed.
