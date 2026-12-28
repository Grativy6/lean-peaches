(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 158 158 145 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 264 262 true 139 587043849186962947215537466404590525087808))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 265 262 true 139 488269358472265500419010866554678160654368))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 267 263 true 140 764016582405162182245723551806891281612896))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork
    (finish (stop 270 266 true 141 1797090529194720539054745641705692971663376))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 272 272 true 142 3009011851873260245004411759163240070774864))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 268 265 true 140 710292116456323870245519290394170863124528))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 268 265 true 140 811770170849814402909338202169688675319920))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 272 true 141 1552982225280149923508433254672518378993672))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 267 266 true 139 544888256154301475134489863372065468317768))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 267 265 true 139 468537693584345424071951308965039931654184))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 267 265 true 139 578431787327779599339067784323107504783464))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 271 267 true 141 1644913847592365539095513808546233499779096))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 267 264 true 139 474367988013088409470232418068295592181848))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 269 266 true 140 830603176768108529415288400747885926285368))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 267 264 true 139 580521717967121018668517080278596568744056))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 135 135 false 139 0))
    (finish (stop 267 266 true 139 132))) (fork
    (finish (stop 279 279 true 144 11325071608554458210754308196197461632483396)) (fork
    (finish (stop 139 140 false 139 0))
    (finish (stop 272 275 true 140 825307533579480961930027205603383845089220))))) (fork (fork
    (finish (stop 270 269 true 140 1023205625765019995475026889482382753136676))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 270 269 true 140 943286533302753215098405579440183306092644))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 140 780130172804806182973185209734868120895508))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 278 278 true 144 11366032644722699416915827719496374346055764))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 989098864633068228770410795035645345529908))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 267 true 139 521036106699754463524325906716930588278900))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 275 276 true 143 5925029573555034812304011523005228090081292))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 274 273 true 142 3123409285117256478177506936863330905620556))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 141 1770218506816633716037151671544486939328556))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 268 true 139 681797343577718226727141326448122639941740))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 274 271 true 142 2891475863265882399747965192878310398361628))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 267 true 139 684900509840361402867047087625670758498396))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 274 271 true 142 3204095548353026916169486836988393379856444))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 941901591637157666866620913371134409310332))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 133 131 false 139 0))
    (finish (stop 265 262 true 139 130))) (fork
    (finish (stop 268 266 true 140 1017345177866446109722624391570561521680450))
    (finish (stop 135 133 false 139 0)))) (fork (fork
    (finish (stop 267 265 true 139 486838932361243430228836009587905423999010))
    (finish (stop 136 134 false 139 0))) (fork
    (finish (stop 273 269 true 142 3068525629675892748967157554251523078226018))
    (finish (stop 136 134 false 139 0))))) (fork (fork (fork
    (finish (stop 268 266 true 139 555915935140017691960284739610104099242002))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 869917348171126950459303040398154520330322))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 266 true 139 663365016331139993252385138917151898337330))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 266 true 139 525411925261878406577925239559373482623090))
    (finish (stop 137 134 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 277 280 true 143 5998471946752615141231108012029491167263754))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 273 true 139 138))) (fork
    (finish (stop 276 277 true 142 2788279690133710391019394728705580158943306))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 272 272 true 140 902974598399567737036964684108791547953194))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 276 276 true 142 3212364389488955022607820629214511279112298))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 273 272 true 140 986409511938767459536693111407339668242458))
    (finish (stop 140 141 false 139 0))) (fork
    (finish (stop 273 272 true 140 903803657480931282711260537033534998577242))
    (finish (stop 140 141 false 139 0)))) (fork (fork
    (finish (stop 273 274 true 139 572820664413395561894043918956435641204794)) (fork
    (finish (stop 143 146 false 139 0))
    (finish (stop 276 280 true 140 1112553895828403149608890064403344204021178)))) (fork
    (finish (stop 272 273 true 139 605277260160619291885477582969257706127482))
    (finish (stop 141 142 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 137 138 false 139 0)) (fork
    (finish (stop 269 271 true 139 134))
    (finish (stop 270 274 true 139 544777572897204242082119469921515102418822)))) (fork
    (finish (stop 269 268 true 139 497156016344968844128819867179246480785478))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 1052044092260844657619134541426038413459494))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 497483886442629817095665335779998660821094))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 959887514727723706350824874363135612420118))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 266 true 139 567307639946163736903188894894574159265878))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 273 270 true 141 1728177487326542200497713291937384400683062))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 766783778560469710106781756021560693489782))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork
    (finish (stop 269 265 true 139 471373326094906785109174700064469522546702))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 271 true 140 1112270108046747159878956271794850147336270))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 273 271 true 141 1506717937152463638264310673447053281984558))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 270 true 140 786936038051065346541392261886588462563438))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 707289757713486766705143532373799828717598))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 474771511960108976351972004092753842536542))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 782962011490877169681998131626735954821182))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 277 273 true 143 5694965692788826124523037429978072786927742))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 132 129 false 139 0))
    (finish (stop 264 260 true 139 129))) (fork
    (finish (stop 265 263 true 139 623207469922628220411790247624179259015233))
    (finish (stop 134 131 false 139 0)))) (fork (fork
    (finish (stop 270 266 true 141 1451771346508816540942150824389442933882913))
    (finish (stop 135 132 false 139 0))) (fork
    (finish (stop 266 263 true 139 588011283776374447875719262167990114713697))
    (finish (stop 135 132 false 139 0))))) (fork (fork (fork
    (finish (stop 269 266 true 140 937733086014625483446097551212250561249297))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 271 267 true 141 1520382006848129619648837597708183117234257))
    (finish (stop 136 132 false 139 0)))) (fork (fork
    (finish (stop 271 267 true 141 1444214238226032800431126210129613566246961))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 269 266 true 140 939248452557570974784304914478814841536625))
    (finish (stop 136 132 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 272 true 140 779459879951856320081636835538583737489417))
    (finish (stop 137 140 false 139 0)))
    (finish (stop 268 268 true 139 137))) (fork
    (finish (stop 268 267 true 139 450529610171598300500397647948607075123273))
    (finish (stop 137 138 false 139 0)))) (fork (fork
    (finish (stop 268 266 true 139 674653358631936162462296736632034820096041))
    (finish (stop 137 137 false 139 0))) (fork
    (finish (stop 268 266 true 139 450699166150704557467545134181790821384297))
    (finish (stop 137 137 false 139 0))))) (fork (fork (fork
    (finish (stop 272 268 true 141 1628823973653429968348986792034037502312473))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 272 268 true 141 1401639125946539594630865988112919274979417))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 270 267 true 140 1102269014121109530914608417952833560641593))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 272 268 true 141 1497922979185971116165775021914643666829433))
    (finish (stop 137 136 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 136 136 false 139 0))
    (finish (stop 268 267 true 139 133))) (fork (fork
    (finish (stop 272 274 true 140 779234837729167692788251591830639866806341))
    (finish (stop 271 274 true 139 538708555093811011376248871352060312341317)))
    (finish (stop 139 140 false 139 0)))) (fork (fork
    (finish (stop 269 269 true 139 556037889636044584045140956210800583770149))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 270 true 140 858348580742881193354893099809907304038501))
    (finish (stop 138 137 false 139 0))))) (fork (fork (fork
    (finish (stop 269 268 true 139 513011393380533726453935766219728193847317))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 268 true 139 560035867443699159601456670805614426849365))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 273 271 true 141 1493214424984574494289404862949676613107765))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 269 true 140 995177049708217095052605500347170619916405))
    (finish (stop 138 136 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 272 274 true 141 1789085644199050305472580512240534913597453))
    (finish (stop 138 136 false 139 0)))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 270 true 139 588344475631282894017097017609126410190925))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 905298575678051355609247849581978580942893))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 269 true 139 613976642009282883487422717739086223769709))
    (finish (stop 138 135 false 139 0))))) (fork (fork (fork
    (finish (stop 269 268 true 139 694983884036935790409149552778107064156189))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 268 true 139 486509692292934220838379716006209583579229))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 273 271 true 141 1399380016070576951152537750750873490817085))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 275 272 true 142 2847482846394413062261518714989036393463933))
    (finish (stop 138 135 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 134 132 false 139 0))
    (finish (stop 266 263 true 139 131))) (fork
    (finish (stop 267 266 true 139 471047659495046878804668097359248166486083))
    (finish (stop 136 134 false 139 0)))) (fork (fork
    (finish (stop 268 266 true 139 497099629036938304691266007063605895233571))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 270 267 true 140 707481753442500969642826259309121081704547))
    (finish (stop 137 135 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 860054744782068227151864627961509138399251))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 281 280 true 145 22512543177786086986945441170863365237506131))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 273 270 true 141 1421708417018361472275049136688572487696435))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 267 true 139 548136407077817328341088725061926253494387))
    (finish (stop 138 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 273 true 139 586315358501384139651860665566246842128395))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 271 true 139 139))) (fork
    (finish (stop 274 273 true 141 1708783282291469022650660109170722423701579))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 139 653552820085461958994050647170213539217451))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 270 269 true 139 524374618580074035783952674063714550284395))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 140 1092620125590022249057672541830360781029403))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 280 277 true 144 11457712259232931980193433920645691758084187))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 794366928862539371933439711729576029716539))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 274 271 true 141 1525145568539646193242844990509185123745915))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 138 139 false 139 0))
    (finish (stop 270 270 true 139 135))) (fork
    (finish (stop 271 273 true 139 657292668704863735404651954268644256514119))
    (finish (stop 140 141 false 139 0)))) (fork (fork
    (finish (stop 274 274 true 140 722188951828879439962322160252360264253479))
    (finish (stop 141 142 false 139 0))) (fork
    (finish (stop 274 274 true 140 742244799118236359918752454145468822192231))
    (finish (stop 141 142 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 282 289 true 143 5605935723779612268201635754051125570174999))
    (finish (stop 144 148 false 139 0)))
    (finish (stop 144 147 false 139 0))) (fork
    (finish (stop 282 287 true 142 3066916296024778428660975217616970397515863)) (fork (fork
    (finish (stop 147 153 false 139 0))
    (finish (stop 277 284 true 139 693467659160224320517090665900678425188055)))
    (finish (stop 146 150 false 139 0))))) (fork (fork
    (finish (stop 282 284 true 143 5687851033603258200255860796383532953894967))
    (finish (stop 143 146 false 139 0))) (fork
    (finish (stop 276 277 true 140 841324226108096222427481448347961856622711))
    (finish (stop 143 146 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 278 284 true 141 1407862868842507622095326973562699545154575))
    (finish (stop 144 151 false 139 0)))
    (finish (stop 275 281 true 139 143))) (fork
    (finish (stop 277 281 true 140 866361905445595512620959599119334599819343))
    (finish (stop 144 149 false 139 0)))) (fork (fork
    (finish (stop 277 280 true 140 895180228276020200477991355885793191133231))
    (finish (stop 144 148 false 139 0))) (fork
    (finish (stop 277 280 true 140 1053867642442089090064454226963388065382511))
    (finish (stop 144 148 false 139 0))))) (fork (fork (fork
    (finish (stop 281 285 true 141 1642667311945624626276679748085925925617695))
    (finish (stop 146 150 false 139 0))) (fork
    (finish (stop 279 284 true 140 1057081522561058313862570766733545947791455))
    (finish (stop 146 150 false 139 0)))) (fork (fork
    (finish (stop 287 295 true 143 5840411113924271437817643136344461154451519))
    (finish (stop 148 154 false 139 0))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 281 301 true 139 654677437086717534401253176948987839643775))
    (finish (stop 284 303 true 140 891093163984791061391943009127182008049791)))
    (finish (stop 155 173 false 139 0)))
    (finish (stop 154 169 false 139 0)))
    (finish (stop 153 167 false 139 0)))
    (finish (stop 152 164 false 139 0)))
    (finish (stop 151 162 false 139 0))) (fork
    (finish (stop 151 161 false 139 0))
    (finish (stop 282 291 true 139 696898287454081973172991196020261297061887))))))))))).

Theorem result : confirms 445546581992395530695971504563591004024895 0 data=true.
Proof. vm_compute;reflexivity. Qed.
