(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 148 148 144 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 266 263 true 140 794944966295620653265294373087973501567040))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 265 262 true 139 454702123086106201676615098014856078426144))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 269 265 true 141 1464229080654450846880546448710069718614112))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork
    (finish (stop 266 263 true 139 605107525588681209300698034583533931986960))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 270 266 true 141 1776345554294513436130127246409799831650384))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 270 266 true 141 1525388973352089911301861754592049881940016))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 266 263 true 139 622567857929789477560210305209384428372080))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 268 271 true 140 944320663728611421718503740630651442446344))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 271 269 true 141 1509850721572218278788668537790973662462024))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 267 265 true 139 527205885592006481673307449916726666330152))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 273 271 true 142 2791877999337490305565512262627800146509928))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 269 266 true 140 1017404783071565720922791871790153830760472))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 271 267 true 141 1470842893518631597830844963889499334508632))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 269 266 true 140 698733443385735386858794243509989469585464))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 269 266 true 140 898345448671277543543308963619868078243960))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 273 275 true 142 3104837426748051045468097833502284315079684))
    (finish (stop 137 139 false 139 0)))
    (finish (stop 268 270 true 139 132))) (fork
    (finish (stop 272 272 true 141 1751797677419463055078931542304417069924420))
    (finish (stop 137 137 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 140 976237181682106409731492339894128927047716))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 278 277 true 144 11431977676116929605447769312271326980866148))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 140 783122220650094175244512394494708073627668))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 267 true 139 575819317507786284638677575507646812782676))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 268 267 true 139 653241009479322531695848550543053968900148))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 267 true 139 552958846246525003127983737076623343616116))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 271 273 true 141 1677412071074835647321581171825323088805900))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 270 true 140 860994544281814396659069729264800150585420))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 140 1008356725701700891062411299658740220821548))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 268 true 139 630581773516376735357947357975814625820780))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 268 267 true 139 595972457226489591439346912785204382793756))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 885434485133102807099977420146726934675548))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 1090512942319974899700476308971560034631740))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 784010573385842219819615095522793959194748))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 137 139 false 139 0)) (fork
    (finish (stop 139 143 false 139 0))
    (finish (stop 273 277 true 141 1584163826193985504906260997858057783028482))))
    (finish (stop 269 270 true 139 130))) (fork
    (finish (stop 269 269 true 139 678453337123152940523749537087677985194050))
    (finish (stop 138 140 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 952198248026570770406946939252426647011362))
    (finish (stop 138 139 false 139 0))) (fork
    (finish (stop 271 270 true 140 1033351131644199303768340142587248765829218))
    (finish (stop 138 139 false 139 0))))) (fork (fork (fork
    (finish (stop 269 267 true 139 685336328580532555257718565025484067831826))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 668979437532511858637001239045792356892754))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 139 664913981729527655567537802921746387435570))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 273 270 true 141 1599242053936680543661994811277452651790450))
    (finish (stop 138 138 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 272 275 true 141 1553720693805663274279127015793455351398410))
    (finish (stop 138 142 false 139 0)))
    (finish (stop 269 270 true 139 138))) (fork
    (finish (stop 275 275 true 142 2930919750468673326646611772835959012327498))
    (finish (stop 138 140 false 139 0)))) (fork (fork
    (finish (stop 269 268 true 139 523266698762938358255123662954341771247658))
    (finish (stop 138 139 false 139 0))) (fork
    (finish (stop 277 275 true 143 5673659164937390761767294080657074073632874))
    (finish (stop 138 139 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 936041441749024474253655369326263279812634))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 584609589233978300930490934843138337931354))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 275 273 true 142 2895841499592123780508689649663250175885370))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 675120215971141911511335221144628131528826))
    (finish (stop 138 138 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 268 271 true 139 590651728380689300563937505073248973516806))
    (finish (stop 138 141 false 139 0)))
    (finish (stop 269 269 true 139 134))) (fork
    (finish (stop 273 272 true 141 1480759499084617381212849585164583989936198))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 810837894001028657535512694170632415346726))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 277 274 true 143 5874833315185764570900903714759690462167142))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 734943704670012054991551196662574344044566))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 266 true 139 518295348862168051301097932326675670892630))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 269 266 true 139 452233292781532637139539466514905396412470))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 266 true 139 624758425666843018918755779244726436233334))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 272 275 true 141 1422198439988048352040118882657835519311886))
    (finish (stop 138 137 false 139 0)))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 277 275 true 143 5927712581138759918065916980136842249633870))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 795097856062289390496353509328309656223790))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 270 true 140 1035686602107758191195221924316274401214574))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 277 273 true 143 5755339310096972230418779303667556373495838))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 695850599829394261381062245842449156014174))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 273 270 true 141 1759163294964239655351088046107821221085246))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 269 true 140 1045347431181122959759486794030391945592958))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 132 129 false 139 0))
    (finish (stop 264 260 true 139 129))) (fork
    (finish (stop 265 263 true 139 449589192392772185165147719171208703377473))
    (finish (stop 134 131 false 139 0)))) (fork (fork
    (finish (stop 270 266 true 141 1523700508833477080511729110753394399641633))
    (finish (stop 135 132 false 139 0))) (fork
    (finish (stop 266 263 true 139 561624001447852794121481779164117704114273))
    (finish (stop 135 132 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 274 276 true 143 5994613986216947054840968842309027363815441))
    (finish (stop 136 133 false 139 0)))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 267 264 true 139 648066897398982091435084501919774323769425))
    (finish (stop 136 132 false 139 0)))) (fork (fork
    (finish (stop 267 264 true 139 509324614655234881826050125478397755785265))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 267 264 true 139 542091078152987530951122210551771246362737))
    (finish (stop 136 132 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 272 true 140 973490298898529984171895043266613814968329))
    (finish (stop 137 140 false 139 0)))
    (finish (stop 268 268 true 139 137))) (fork
    (finish (stop 270 269 true 140 774651346886970023416232959339943419707465))
    (finish (stop 137 138 false 139 0)))) (fork (fork
    (finish (stop 268 266 true 139 508788400438637274450160937622116746919977))
    (finish (stop 137 137 false 139 0))) (fork
    (finish (stop 268 266 true 139 685184881124976084829236678741247098093673))
    (finish (stop 137 137 false 139 0))))) (fork (fork (fork
    (finish (stop 268 265 true 139 467502926469294045651819118929214726733849))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 268 265 true 139 679555414277768310768493817695933699194969))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 272 268 true 141 1403693752420589432188722038235928945754169))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 270 267 true 140 1050791949051857975174900787749300236976249))
    (finish (stop 137 136 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 270 273 true 140 921263763554789701718317181115931088137221))
    (finish (stop 138 140 false 139 0)))
    (finish (stop 269 271 true 139 133))) (fork
    (finish (stop 269 270 true 139 578034952297994633530209471594320896196677))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 269 269 true 139 665929134613604466089206231223632618586149))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 277 277 true 143 5947996261953712369056237152001438521491557))
    (finish (stop 138 137 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 864872889857059739292261996337089791131669))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 269 true 140 899961000749758912725114420183652343218261))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 786052764583441544661334837151945262628917))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 268 true 139 454276959839452848723605100921410562293877))
    (finish (stop 138 136 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 268 265 true 139 659473122233666946891762200643816774172685))
    (finish (stop 138 136 false 139 0)))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 273 273 true 141 1517403934598791411479677287827520905805901))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 275 273 true 142 2892468812251717199533845944538853791498285))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 271 270 true 140 720865597446079791277319741124176190111853))
    (finish (stop 138 135 false 139 0))))) (fork (fork (fork
    (finish (stop 269 268 true 139 664501852671365422701773510221348680499229))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 271 269 true 140 858332445619546067567082430020722498732125))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 273 271 true 141 1401162494603083178108869774426742647160893))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 271 269 true 140 958235145249362713112862894527859283460221))
    (finish (stop 138 135 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 139 143 false 139 0)) (fork (fork (fork (fork (fork (fork
    (finish (stop 271 286 true 139 457339501141741294894775472388296476196995))
    (finish (stop 274 287 true 140 891093163984791061391943009127182008049795)))
    (finish (stop 145 157 false 139 0)))
    (finish (stop 144 154 false 139 0)))
    (finish (stop 143 152 false 139 0)))
    (finish (stop 142 148 false 139 0)))
    (finish (stop 141 146 false 139 0)))) (fork
    (finish (stop 273 274 true 140 854432682196427455139348028287597158596675))
    (finish (stop 140 142 false 139 0)))) (fork (fork
    (finish (stop 273 273 true 140 1034684187334879296414769671652379788836899))
    (finish (stop 140 141 false 139 0))) (fork
    (finish (stop 275 277 true 141 1550047484826772099834921035722927181398115))
    (finish (stop 140 141 false 139 0))))) (fork (fork (fork
    (finish (stop 271 271 true 139 559676841872715960022224637111759232040979))
    (finish (stop 140 140 false 139 0))) (fork
    (finish (stop 271 271 true 139 555340464931923440580702710074791130300499))
    (finish (stop 140 140 false 139 0)))) (fork (fork
    (finish (stop 271 271 true 139 561130873633194335054057744289326799257651))
    (finish (stop 140 140 false 139 0))) (fork
    (finish (stop 271 271 true 139 508084109108826243258751210721558910730355))
    (finish (stop 140 140 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 272 276 true 140 712157885101731751282612452076126420434955))
    (finish (stop 140 144 false 139 0)))
    (finish (stop 271 274 true 139 139))) (fork
    (finish (stop 273 274 true 140 1012171931868057640051295338055422456102987))
    (finish (stop 140 142 false 139 0)))) (fork (fork
    (finish (stop 279 279 true 143 5909827066193704857731866807632955338391595))
    (finish (stop 140 141 false 139 0))) (fork
    (finish (stop 273 273 true 140 1047704650878148034945597582875916601655403))
    (finish (stop 140 141 false 139 0))))) (fork (fork (fork
    (finish (stop 275 275 true 141 1478519546973319472563888368053928513765403))
    (finish (stop 140 140 false 139 0))) (fork
    (finish (stop 271 271 true 139 678581881681695701740778309866719753011291))
    (finish (stop 140 140 false 139 0)))) (fork (fork
    (finish (stop 275 275 true 141 1683466824489695960124654943998321021157435))
    (finish (stop 140 140 false 139 0))) (fork
    (finish (stop 273 272 true 140 816677680610252312312099057836243707494523))
    (finish (stop 140 140 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 271 277 true 139 687640901515782119564793718609508626514951))
    (finish (stop 141 145 false 139 0)))
    (finish (stop 272 275 true 139 135))) (fork
    (finish (stop 272 274 true 139 619526561894969560715655555685489060085831))
    (finish (stop 141 143 false 139 0)))) (fork (fork
    (finish (stop 278 277 true 142 2861121017386749628177461071813074709643303))
    (finish (stop 141 142 false 139 0))) (fork
    (finish (stop 274 274 true 140 697985954223117273260132878799817335111783))
    (finish (stop 141 142 false 139 0))))) (fork (fork (fork
    (finish (stop 272 272 true 139 569994805202996535116624813636864568197143))
    (finish (stop 141 141 false 139 0))) (fork
    (finish (stop 274 273 true 140 855139393002454087737860373802823964426327))
    (finish (stop 141 141 false 139 0)))) (fork (fork
    (finish (stop 276 275 true 141 1401717683923736997054386789963090727272503))
    (finish (stop 141 141 false 139 0))) (fork
    (finish (stop 272 272 true 139 474693901854709156531407577367316654981239))
    (finish (stop 141 141 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 274 279 true 140 896877844380971199893410858040200304656399))
    (finish (stop 142 142 false 139 0)))
    (finish (stop 142 141 false 139 0))) (fork
    (finish (stop 275 278 true 140 977769169092932190068771181862438509215823))
    (finish (stop 142 141 false 139 0)))) (fork (fork
    (finish (stop 275 277 true 140 977420673689149822549458266861684888961071))
    (finish (stop 142 141 false 139 0))) (fork
    (finish (stop 275 277 true 140 1117731206305588446076400059401488249651311))
    (finish (stop 142 141 false 139 0))))) (fork (fork (fork
    (finish (stop 274 275 true 139 663539928143553356303361726678249922101279))
    (finish (stop 143 146 false 139 0))) (fork
    (finish (stop 276 277 true 140 990364811379666083237746425969022131503199))
    (finish (stop 143 146 false 139 0)))) (fork (fork
    (finish (stop 275 278 true 139 614254377370280741891293245286854904774719))
    (finish (stop 144 147 false 139 0))) (fork
    (finish (stop 276 279 true 139 637008590875996803603437265112270091845759)) (fork
    (finish (stop 146 150 false 139 0))
    (finish (stop 277 282 true 139 696898287454081973172991196020261297061887))))))))))).

Theorem result : confirms 445546581992395530695971504563591004024897 0 data=true.
Proof. vm_compute;reflexivity. Qed.
