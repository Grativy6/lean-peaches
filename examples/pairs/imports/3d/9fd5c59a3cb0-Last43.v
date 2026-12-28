(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 152 152 146 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 266 263 true 140 943282023365846085134645928768021836333120))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 267 263 true 140 716950053722128109035652723991470984396832))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 273 270 true 143 5777154926144020991418821194556444917104736))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork
    (finish (stop 266 263 true 139 671587209453077572011425055130631829192720))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 272 272 true 142 3129955644373279701025685288777092853399632))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 266 263 true 139 595575116611757116818384003722318547255344))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 270 266 true 141 1731899007916015147777794755893431040475248))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 266 269 true 139 606458581217716246344140766406236019271688))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 269 268 true 140 974958362895140103335637140048256729874504))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 140 911878292843853854176614446442688861437992))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 269 267 true 140 1025630597705084053969804855587532573769832))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 269 266 true 140 725857633966491607425362382335820368445464))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 269 266 true 140 994781811797990932138759798945015169810520))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 271 267 true 141 1503044016920024084792468618749089054457912))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 269 266 true 140 948707238975576436135888405519769773539448))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 136 138 false 139 0)) (fork (fork
    (finish (stop 270 275 true 140 1045347431181122959759486794030391945592964))
    (finish (stop 271 275 true 140 1074888499508638694400895047116777758709380)))
    (finish (stop 138 141 false 139 0)))) (fork
    (finish (stop 272 272 true 141 1556272292591684707921165403529726358716484))
    (finish (stop 137 137 false 139 0)))) (fork (fork
    (finish (stop 268 268 true 139 609409999170353028851570670268456829452324))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 268 268 true 139 620492332020007848476309459983336703262820))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 141 1811690525614148617136280986820694004203540))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 274 271 true 142 2872522171976123635518037956007306519904340))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 141 1398400425939899118283972999432866749218868))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 272 270 true 141 1693330128390320028809617890232336562258036))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 267 264 true 139 561440005809180543250646590123099695939596))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 269 true 139 632699757438608840667583111760855710040140))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 141 1701741307096348032032489501811557516967980))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 268 true 139 639124057231288497215163674048706260238444))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 274 271 true 142 3020067033766480457413621957431403279810588))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 267 true 139 601577469339850575312996196157090928001116))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 903945073310346327876637824252142946353212))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 784010573385842219819615095522793959194748))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 133 131 false 139 0))
    (finish (stop 265 262 true 139 130))) (fork
    (finish (stop 268 266 true 140 1058342266632949944540827702068019768328258))
    (finish (stop 135 133 false 139 0)))) (fork (fork
    (finish (stop 273 269 true 142 3207910541538580991233262127912916548059170))
    (finish (stop 136 134 false 139 0))) (fork
    (finish (stop 281 277 true 146 44652169601883545465771323133148754528436322))
    (finish (stop 136 134 false 139 0))))) (fork (fork (fork
    (finish (stop 272 269 true 141 1521072679491901319787526779169980621520914))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 266 true 139 514157848843430890685856894535256009343058))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 845715697668099581730950785412555717214258))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 850929227605638024525084358165547626528882))
    (finish (stop 137 134 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 273 true 139 674281847243115443097922206849750288905226))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 273 true 139 138))) (fork
    (finish (stop 270 272 true 139 510731849633175487547229931690687494881354))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 274 275 true 141 1620845742719415667084187850175665225596970))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 270 271 true 139 482918614309159211261207711223720529887338))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 271 271 true 139 555290267943092012641079259260789184266266))
    (finish (stop 140 141 false 139 0))) (fork
    (finish (stop 275 275 true 141 1610047128172596758437224931004112120578138))
    (finish (stop 140 141 false 139 0)))) (fork (fork (fork
    (finish (stop 275 279 true 140 1025177470300658911477570468172816621502522))
    (finish (stop 276 280 true 140 929431790436928272926472616691584927644474)))
    (finish (stop 142 145 false 139 0))) (fork
    (finish (stop 274 276 true 140 944793991755985643806059597534304439107706))
    (finish (stop 141 142 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 137 139 false 139 0)) (fork (fork (fork (fork (fork (fork
    (finish (stop 144 152 false 139 0))
    (finish (stop 273 287 true 141 1448314157257155768697770407479034866974982)))
    (finish (stop 143 150 false 139 0)))
    (finish (stop 142 149 false 139 0)))
    (finish (stop 141 145 false 139 0)))
    (finish (stop 140 144 false 139 0)))
    (finish (stop 139 142 false 139 0))))
    (finish (stop 269 269 true 139 134))) (fork
    (finish (stop 273 272 true 141 1457985315176058905522234866449300485832774))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 273 271 true 141 1661504066499562155337133423513648718938150))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 279 278 true 144 11433258177002845601230793174888805759451238))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 275 272 true 142 3021601914230101362928798792547207810646038))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 941703906649408361723492124872688848076886))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 1066624331818804059145065669735433981919286))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 266 true 139 582733553352107118681029015226903062118518))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork
    (finish (stop 269 265 true 139 678780000565279352498449589436966232784910))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 271 true 140 709793222470675352987550308656014201716814))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 275 273 true 142 2893279466002747962435972876316259198697518))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 271 true 141 1478900397338293185108648639074971655602286))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 1052970474640296921440485410037421473529886))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 497019324138205152716622655412940363006046))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 275 272 true 142 2973275181664457922927672340386807346626622))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 522673715590561479879743397015195972796542))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 133 132 false 139 0))
    (finish (stop 265 264 true 139 129))) (fork
    (finish (stop 270 267 true 141 1529677226676367530900906644714113478950977))
    (finish (stop 135 133 false 139 0)))) (fork (fork
    (finish (stop 267 265 true 139 631884185271995962495521044928116964720673))
    (finish (stop 136 133 false 139 0))) (fork
    (finish (stop 269 267 true 140 927875780649731271092444180743569073504353))
    (finish (stop 136 133 false 139 0))))) (fork (fork (fork
    (finish (stop 270 267 true 140 1139060508853210591160648078813950869766161))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 270 267 true 140 953469307244636335786417073674416220536913))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 270 267 true 140 884107612858154420766483184302101169700913))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 268 265 true 139 531850705673460539066271280959371471749233))
    (finish (stop 137 136 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 273 true 140 984444606708758408638679983330594219866121))
    (finish (stop 138 141 false 139 0)))
    (finish (stop 269 271 true 139 137))) (fork
    (finish (stop 277 277 true 143 5975953392666877530075959194416329418342473))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 1009293196749208556886242690673552788553769))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 275 274 true 142 3027374727202274583354065494249504184991849))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 1122337295072012204198390694643940282335257))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 788286479271569021296010840186056989474905))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 984514700016503421069902702502278158352441))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 268 true 139 662870050761988126826653735277084475916409))
    (finish (stop 138 137 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 138 140 false 139 0))
    (finish (stop 270 272 true 139 133))) (fork
    (finish (stop 273 275 true 140 992465562987364436792893301593494817603653))
    (finish (stop 140 141 false 139 0)))) (fork (fork
    (finish (stop 274 277 true 139 460811123081729296396379675891597764984869)) (fork
    (finish (stop 144 148 false 139 0))
    (finish (stop 275 280 true 139 452504595029290715839026213467790099600805)))) (fork
    (finish (stop 273 276 true 139 661075001532614447915524033443858510512229))
    (finish (stop 142 145 false 139 0))))) (fork (fork (fork
    (finish (stop 275 276 true 140 721353490987177031519430267252466145820693))
    (finish (stop 142 144 false 139 0))) (fork
    (finish (stop 283 286 true 144 11393739593917064908535038690443612068511829))
    (finish (stop 142 144 false 139 0)))) (fork (fork
    (finish (stop 275 278 true 139 633685637951976959046958187359380768292917)) (fork (fork (fork (fork (fork (fork
    (finish (stop 150 161 false 139 0))
    (finish (stop 278 295 true 140 891093163984791061391943009127182008049845)))
    (finish (stop 149 160 false 139 0)))
    (finish (stop 148 154 false 139 0)))
    (finish (stop 147 153 false 139 0)))
    (finish (stop 146 151 false 139 0)))
    (finish (stop 145 150 false 139 0)))) (fork
    (finish (stop 276 277 true 140 977296274708918406730303487772279424680053))
    (finish (stop 143 146 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 272 276 true 140 833283787626809303669615938884413101670413))
    (finish (stop 140 139 false 139 0)))
    (finish (stop 140 138 false 139 0))) (fork
    (finish (stop 271 273 true 139 457505061420611752854596717111928885870669))
    (finish (stop 140 138 false 139 0)))) (fork (fork
    (finish (stop 271 272 true 139 636876980932356984059407471639739404124205))
    (finish (stop 140 138 false 139 0))) (fork
    (finish (stop 273 274 true 140 783097726059736928843898406024146432557165))
    (finish (stop 140 138 false 139 0))))) (fork (fork (fork
    (finish (stop 275 274 true 141 1596419186150542927112275187800834192703517))
    (finish (stop 140 138 false 139 0))) (fork
    (finish (stop 271 271 true 139 502915122549836362845741406244953940557917))
    (finish (stop 140 138 false 139 0)))) (fork (fork
    (finish (stop 271 271 true 139 578925998904526250156837670208241003397181))
    (finish (stop 140 138 false 139 0))) (fork
    (finish (stop 271 271 true 139 566229858556441603203055346766462303862909))
    (finish (stop 140 138 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 137 138 false 139 0))
    (finish (stop 269 270 true 139 131))) (fork (fork (fork
    (finish (stop 271 277 true 139 586511423507140056041190553237195262525507))
    (finish (stop 272 277 true 139 574695353642735157592906115898437779754563)))
    (finish (stop 141 145 false 139 0)))
    (finish (stop 140 142 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 139 473868598235514575079535298295109292916771))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 272 271 true 140 818783314702405262910857390711568456482915))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 140 1139712249647200542970674383037064875606035))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 270 true 140 1061264992351092117784854700895000495915091))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 274 271 true 141 1410565013215410601300322505573237409185843))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 652704115050225090230685418880060400599155))
    (finish (stop 139 139 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 271 275 true 140 1028792793130666722536968134968569373556747))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 271 true 139 139))) (fork
    (finish (stop 272 272 true 140 743127005308367274232197141796663882416203))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 140 783572176764752900819823735202602360504363))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 274 272 true 141 1450311029297952268285265330870696934375531))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 140 844864967717412824068801158910668678627355))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 665504833135209781144568353377917752836187))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 139 553796058583324971199324101955982574223419))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 274 271 true 141 1611577289737564562962542140796854249455739))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 273 276 true 141 1545109877265172493295857208833902465807367))
    (finish (stop 139 142 false 139 0)))
    (finish (stop 270 270 true 139 135))) (fork
    (finish (stop 270 269 true 139 670503949652423315770666606752647513899079))
    (finish (stop 139 140 false 139 0)))) (fork (fork
    (finish (stop 278 275 true 143 5901118461154972425692797856383512468258855))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 486220188189627166757085112619618420129895))
    (finish (stop 139 139 false 139 0))))) (fork (fork (fork
    (finish (stop 274 271 true 141 1554119422206206243045296504420366106492951))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 272 270 true 140 885720417686681003616900383871361949368407))
    (finish (stop 139 138 false 139 0)))) (fork (fork
    (finish (stop 270 267 true 139 590870161616020625425985927895481300549687))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 272 270 true 140 839136316827034250900681781926740409450615))
    (finish (stop 139 138 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 273 276 true 141 1646492774912252210965683330620649414066191))
    (finish (stop 139 138 false 139 0)))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 489869103852633959589271910402593430437967))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 270 266 true 139 482307429573807055859368631152097829584943))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 520647972124985268089437995055328727662703))
    (finish (stop 139 137 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 140 966625217643902389241341504983922101977119))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 673670829301790274120372231862499068084319))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 903426434072272966555143315987898648494143))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 127))
    (finish (stop 139 137 false 139 0)))))))))).

Theorem result : confirms 445546581992395530695971504563591004024922 0 data=true.
Proof. vm_compute;reflexivity. Qed.
