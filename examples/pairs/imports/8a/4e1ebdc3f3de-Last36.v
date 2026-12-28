(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 153 153 147 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 264 262 true 139 675710260193166698300737159433448977334336))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 267 263 true 140 948700493344160888045121138342675922026528))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 271 266 true 142 3211386419402094326848706729881434612301920))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork
    (finish (stop 266 263 true 139 678238106599696730473174854217068501270544))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 268 265 true 140 843986766958949188531578967982555852177488))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 268 265 true 140 1097076538017175426370107269594798736015408))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 268 265 true 140 935531931081356350003665869938270998102128))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 268 271 true 140 968581838878330337000206913984809956888584))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 267 266 true 139 518940314514752014375512411150928421322824))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 140 832696744468283140596587285120198622838824))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 267 265 true 139 617709488066820741766125862160089135186024))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 269 266 true 140 1071880315612582457235893125740184687607832))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 279 274 true 145 22604091282169990381303147524932252966322264))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 271 267 true 141 1696210413767530180488305583007793969889336))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 275 271 true 143 5831078639557201509908387272950780071510136))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 136 139 false 139 0)) (fork
    (finish (stop 138 141 false 139 0))
    (finish (stop 270 275 true 140 982014291173673490227682028854113991893764))))
    (finish (stop 268 270 true 139 132))) (fork
    (finish (stop 268 269 true 139 635939174941895577553545499350397735665732))
    (finish (stop 137 137 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 141 1459815636242817138911273369263376233922596))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 270 269 true 140 1126166032840864400408430122587598509572196))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 140 979221459937009256282271007683554572238868))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 280 280 true 145 22375286799969964245767027235701415938621524))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 1035156807315203950453395897076726336847924))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 274 271 true 142 3073770620396837140464662828931162254082164))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 272 true 140 879141398079726837265896937310009961545740))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 269 true 139 511484849286513257962006814841480834711628))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 141 1614532577020072546838446717489894674923564))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 284 283 true 147 89516167512963353411995040043004929551368300))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 274 271 true 142 2920643213294716284835915005415921912119324))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 267 true 139 513334458990012978826177593711563636736092))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 1138456074876156927478895628336697597493308))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 958235145249362713112862894527859283460220))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 133 131 false 139 0))
    (finish (stop 265 262 true 139 130))) (fork
    (finish (stop 272 269 true 142 3038233455819942067301034397632253139091522))
    (finish (stop 135 133 false 139 0)))) (fork (fork
    (finish (stop 267 265 true 139 505222360455819775800121719104217469157410))
    (finish (stop 136 134 false 139 0))) (fork
    (finish (stop 281 277 true 146 44680786093184601153900530977533229013139554))
    (finish (stop 136 134 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 281 282 true 146 45043419300929568291412273444314480943038482))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 272 269 true 141 1667656158192146612292710557756816627859538))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 266 true 139 665401425292579036788979144732423128875058))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 272 269 true 141 1650231239854989916546584850109806669725810))
    (finish (stop 137 134 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 276 true 139 462643702341931768716340489907277488768010))
    (finish (stop 140 145 false 139 0)))
    (finish (stop 271 274 true 139 138))) (fork
    (finish (stop 273 274 true 140 960074441364781297271197889744449874952266))
    (finish (stop 140 143 false 139 0)))) (fork (fork
    (finish (stop 275 278 true 140 983373814961603535508617157397647630270506)) (fork (fork
    (finish (stop 144 149 false 139 0))
    (finish (stop 274 282 true 139 623476949452187646204292033229499312119466)))
    (finish (stop 143 147 false 139 0)))) (fork
    (finish (stop 278 280 true 142 2909505741021561821879150486478428053700714))
    (finish (stop 141 143 false 139 0))))) (fork (fork (fork
    (finish (stop 276 275 true 142 3027043971265883700889134985799998665392154))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 271 true 140 827009478202904657988805338704468890353754))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 270 270 true 139 600998523824274064403496401204137873637434))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 270 true 139 688731510647979450049870205441898859987066))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 270 274 true 140 877070078691678525871799677918756590002694))
    (finish (stop 138 141 false 139 0)))
    (finish (stop 269 269 true 139 134))) (fork
    (finish (stop 277 275 true 143 5867224651795702337196492165077394310299718))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 139 580140264071599265735784399524244211367974))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 485965064683483058001557266682482190712934))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 277 273 true 143 6013014738507821647042267445614627812016150))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 273 270 true 141 1572337544381629408545188577050649954353238))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 273 270 true 141 1495244862439580049824684073313781724217398))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 837775187359350497046828283497013336604790))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork
    (finish (stop 269 265 true 139 499629146585138241238149990328964714463246))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 271 true 140 729254130951718589808293613071899182497870))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 275 273 true 142 3093862527392953093174953948996188537618478))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 271 true 141 1452685362805423074263239756232122699874414))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 269 265 true 139 521073843017440191576677618582026157293598))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 269 true 140 822531263812865565162121682365874484281438))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 269 265 true 139 673125520441002455562613466112056937676862))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 522673715590561479879743397015195972796542))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 132 129 false 139 0))
    (finish (stop 264 260 true 139 129))) (fork
    (finish (stop 269 266 true 141 1722166935629807130536666263313467196833857))
    (finish (stop 134 131 false 139 0)))) (fork (fork
    (finish (stop 272 267 true 142 2916093966374896157988549765670372233969697))
    (finish (stop 135 132 false 139 0))) (fork
    (finish (stop 266 263 true 139 487294047667759961762282352459967000215649))
    (finish (stop 135 132 false 139 0))))) (fork (fork (fork
    (finish (stop 267 264 true 139 535659946638530260485757751393874959400977))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 267 264 true 139 470397327230259052367785252414345957081169))
    (finish (stop 136 132 false 139 0)))) (fork (fork
    (finish (stop 271 267 true 141 1534088910719324775378764166253029837766705))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 269 266 true 140 1074111925009908539249125178814858602217585))
    (finish (stop 136 132 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 272 true 140 859238574214259011471385335168498544807945))
    (finish (stop 137 140 false 139 0)))
    (finish (stop 268 268 true 139 137))) (fork
    (finish (stop 270 269 true 140 798206678665749906373713057910498323857481))
    (finish (stop 137 138 false 139 0)))) (fork (fork
    (finish (stop 276 273 true 143 5891137816019507706486012652686213904334889))
    (finish (stop 137 137 false 139 0))) (fork
    (finish (stop 270 268 true 140 751653965513572510019317256889831572635753))
    (finish (stop 137 137 false 139 0))))) (fork (fork (fork
    (finish (stop 278 274 true 144 11242253708856225732899443672771960191844377))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 272 268 true 141 1565727804458703237617333929029859048161369))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 272 268 true 141 1721743714662573855586043565135051469357113))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 270 267 true 140 931012555895687636035792925933317826543737))
    (finish (stop 137 136 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 137 140 false 139 0)) (fork (fork (fork (fork (fork
    (finish (stop 143 150 false 139 0))
    (finish (stop 271 284 true 140 1078542940621847548493328248525129318146309)))
    (finish (stop 142 148 false 139 0)))
    (finish (stop 141 147 false 139 0)))
    (finish (stop 140 143 false 139 0)))
    (finish (stop 139 142 false 139 0))))
    (finish (stop 269 271 true 139 133))) (fork
    (finish (stop 269 270 true 139 514368124648420098742593062946661585649733))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 269 269 true 139 629664590890265931789362353517671481344037))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 270 true 140 842125654532062643804531316191128813830245))
    (finish (stop 138 137 false 139 0))))) (fork (fork (fork
    (finish (stop 269 268 true 139 523950341840566464867036764659251201179669))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 277 278 true 143 5697199009035742823664331032991616729088085))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 946122474392436227554293310860416048431157))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 268 true 139 591751036075511987962808442323844919722101))
    (finish (stop 138 136 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 273 true 140 1073932146624147458152599855125966257586189))
    (finish (stop 138 136 false 139 0)))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 275 274 true 142 3080409997637897896421769354782094435287117))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 727020120295928930964151113894571154604077))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 271 270 true 140 730549688009370795869360427461848640520301))
    (finish (stop 138 135 false 139 0))))) (fork (fork (fork
    (finish (stop 269 268 true 139 490171603182444193934222161154278340689949))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 271 269 true 140 865643988014189218015786088529816383914077))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 275 272 true 142 2944752939284308504191217186865767472169021))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 273 271 true 141 1829358004566965179579101889553185904787581))
    (finish (stop 138 135 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 134 132 false 139 0))
    (finish (stop 266 263 true 139 131))) (fork
    (finish (stop 267 266 true 139 482792490718468769392099511930127615262787))
    (finish (stop 136 134 false 139 0)))) (fork (fork
    (finish (stop 278 275 true 144 11304593973921070180285189597097785334693923))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 270 267 true 140 1017753467013382376695833629866931288801379))
    (finish (stop 137 135 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 274 271 true 142 3026555767168983686194842571862544579821587))
    (finish (stop 138 136 false 139 0)))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 273 270 true 141 1588606062071253482433060137514102748610643))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 275 275 true 142 3200368813426591879747510287200821000011827))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 277 276 true 143 5986258032697115728574669324396148618690675))
    (finish (stop 138 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 275 279 true 142 3040622106326583205013810023229211284361227))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 271 true 139 139))) (fork
    (finish (stop 274 273 true 141 1567641900914759331083808570153871926624331))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 140 926315180851508222173016672961268719550507))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 270 269 true 139 580370144437226669980385018029753975701611))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 140 919129412522235077413946848383368005943323))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 270 true 140 798419188019641984641655632234672692396123))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 812903004139970821692866342294191050063931))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 473673054753946341141017453545021350346875))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 140 143 false 139 0))
    (finish (stop 272 275 true 139 135))) (fork
    (finish (stop 275 278 true 140 878998041591377652699407003288014581399623))
    (finish (stop 142 144 false 139 0)))) (fork (fork
    (finish (stop 276 280 true 139 632986100529024275596997449581555078922279)) (fork (fork (fork (fork (fork (fork
    (finish (stop 151 163 false 139 0))
    (finish (stop 279 297 true 140 891093163984791061391943009127182008049831)))
    (finish (stop 150 158 false 139 0)))
    (finish (stop 149 157 false 139 0)))
    (finish (stop 148 155 false 139 0)))
    (finish (stop 147 154 false 139 0)))
    (finish (stop 146 151 false 139 0)))) (fork
    (finish (stop 281 285 true 142 2883113762909568730690176451206937904676967))
    (finish (stop 144 148 false 139 0))))) (fork (fork (fork (fork (fork
    (finish (stop 279 293 true 140 1067779133967332040182479773636057633652759))
    (finish (stop 284 296 true 142 3040283018743222079248360511158785796957719)))
    (finish (stop 147 154 false 139 0)))
    (finish (stop 146 150 false 139 0))) (fork
    (finish (stop 276 279 true 139 653094333888755341206921541827621944295511))
    (finish (stop 145 149 false 139 0)))) (fork (fork
    (finish (stop 277 279 true 140 1076993163796394609121849387250012104163383))
    (finish (stop 144 147 false 139 0))) (fork
    (finish (stop 277 279 true 140 982884349203198193059991092653697993277559))
    (finish (stop 144 147 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 275 282 true 140 976529274558690804997631055056406772146191))
    (finish (stop 143 150 false 139 0)))
    (finish (stop 274 278 true 139 143))) (fork
    (finish (stop 276 279 true 140 1131069251832257699743647653050263978115151))
    (finish (stop 143 148 false 139 0)))) (fork (fork
    (finish (stop 276 278 true 140 1049145265437977452347136373236434976374831))
    (finish (stop 143 147 false 139 0))) (fork
    (finish (stop 274 276 true 139 691637452277014485819764097139495495794799))
    (finish (stop 143 147 false 139 0))))) (fork (fork (fork
    (finish (stop 277 279 true 140 1131530073028000737086273594040356033265695))
    (finish (stop 144 147 false 139 0))) (fork
    (finish (stop 277 279 true 140 871191662312706899643637024278024686665823))
    (finish (stop 144 147 false 139 0)))) (fork (fork
    (finish (stop 282 284 true 142 3111307653656766106892302263913044290568255))
    (finish (stop 145 149 false 139 0))) (fork
    (finish (stop 283 287 true 142 2938678520729224570469703109780750274134143)) (fork
    (finish (stop 147 153 false 139 0))
    (finish (stop 278 283 true 139 696898287454081973172991196020261297061887))))))))))).

Theorem result : confirms 445546581992395530695971504563591004024915 0 data=true.
Proof. vm_compute;reflexivity. Qed.
