import CarryMore
noncomputable section
namespace Window.Hundred
open Window.Exponents Finset

set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 16384

def labels1 := initial ++ []

theorem cap1 : carryMore group1 144403552893600 37 initial labels1 = true :=
  by decide +kernel

def labels2 := initial ++ [5342931457063206,42743451656505600,42743451656505614,69458108941821609,90829834770074412,101515697684200815,144259149340706416,165630875168959202,170973806626022412,203031395368401603,203031395368401611]

theorem cap2 : carryMore group2 5342931457063200 41 labels1 labels2 = true :=
  by decide +kernel

def labels3 := initial ++ [918984210614870400,4087342564653348016,4365175000420634403,6892381579611528015,8270857895533833602]

theorem cap3 : carryMore group3 219060189739591200 43 labels2 labels3 = true :=
  by decide +kernel

def labels4 := initial ++ [53990322373623636015,64788386848348363202,107980644747247272003,201898693899504201616,302345805292292361600]

theorem cap4 : carryMore group4 9419588158802421600 47 labels3 labels4 = true :=
  by decide +kernel

def labels5 := initial ++ [302345805292292361600,1436142575138388717603,2267593539692192712015,2721112247630631254402,2858222554681787092816]

theorem cap5 : carryMore group5 442720643463713815200 7 labels4 labels5 = true :=
  by decide +kernel

def labels6 := initial ++ [12018245760368621373602,18353445075911770624816,20030409600614368956003,56085146881720233076800,92139884162826097197615]

theorem cap6 : carryMore group6 3099044504245996706400 53 labels5 labels6 = true :=
  by decide +kernel

def labels7 := initial ++ [1654511833010746875765602,4490817832457741519935200,7409574587702613915388816,9217994498202732593551203,9454353331489982147232015]

theorem cap7 : carryMore group7 164249358725037825439200 59 labels6 labels7 = true :=
  by decide +kernel

def labels8 := initial ++ [17100286752479845616301616,28835777661044445549057615,43253666491566668323586400,57671555322088891098115203,389282998424100014912277602]

theorem cap8 : carryMore group8 9690712164777231700912800 61 labels7 labels8 = true :=
  by decide +kernel

def labels9 := initial ++ [28835777661044445549057615,57671555322088891098115203,608233728803890979371982416,634387108542977802079267200,980416440475511148667958402]

theorem cap9 : carryMore group9 591133442051411133755680800 2 labels8 labels9 = true :=
  by decide +kernel

def labels10 := initial ++ [7727988413159911407147436800,32529439599580092202178745616,36707944962509579183950324803,57959913098699335553605776015,69551895718439202664326931202]

theorem cap10 : carryMore group10 1182266884102822267511361600 67 labels9 labels10 = true :=
  by decide +kernel

def labels11 := initial ++ [137171794333588427476867003215,274343588667176854953734006403,1062283895653138287204574699216,3017779475338945404491074070400,4663841007342006534213478108802]

theorem cap11 : carryMore group11 79211881234889091923261227200 71 labels10 labels11 = true :=
  by decide +kernel

def labels12 := initial ++ [90121868877167596852301621102415,190257278740687148910414533438402,316008723685572167774091214046416,340460393535966476997583901942400,362956567806674979103790090467200]

theorem cap12 : carryMore group12 5624043567677125526551547131200 73 labels11 labels12 = true :=
  by decide +kernel

def labels13 := initial ++ [12657115806748871380145472119270400,16612464496357893686440932156542402,20843767745707080339687238242926416,23764601852911194295084777703390400,30060650041028569527845496283267215]

theorem cap13 : carryMore group13 410555180440430163438262940577600 79 labels12 labels13 = true :=
  by decide +kernel

def labels14 := initial ++ [16612464496357893686440932156542402,23764601852911194295084777703390400,45090975061542854291768244424900800,85711486255295046162932782854187216,94928368550616535351091040894528015]

theorem cap14 : carryMore group14 32433859254793982911622772305630400 3 labels13 labels14 = true :=
  by decide +kernel

def labels15 := initial ++ [1378834553197705175974597368993019202,3742550930108056906216764287266766400,5048091952238774431641216945615638416,5180748223365154477243105574298624000,7879054589701172434140556394245824015]

theorem cap15 : carryMore group15 97301577764381948734868316916891200 83 labels14 labels15 = true :=
  by decide +kernel

def labels16 := initial ++ [17530896462085108665962737977196958402,21200153861126177921629357553819577616,344374048310000627766994058346581347200,560988686786723477310807615270302668800,613581376172978803308695829201893544015]

theorem cap16 : carryMore group16 8076030954443701744994070304101969600 89 labels15 labels16 = true :=
  by decide +kernel

def labels17 := initial ++ [18705466525044810946582241421669154612802,27207951309156088649574169340609679436815,34126411530748005027077190140405120184000,38834604920917556764363131239067885475216,40811926963734132974361254010914519155200]

theorem cap17 : carryMore group17 718766754945489455304472257065075294400 97 labels16 labels17 = true :=
  by decide +kernel

theorem survivors {b : ℕ} (h : keep coreIDs b) : b%ceiling ∈ labels17 := by
  have p1 : b%5342931457063200 ∈ labels1 :=
    next_screen h h.1 (by decide) (by decide) rfl
      (List.mem_cons_self ..) (by decide +kernel) cap1
  have p2 : b%219060189739591200 ∈ labels2 :=
    next_screen h p1 (by decide) (by decide) rfl
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by decide +kernel) cap2
  have p3 : b%9419588158802421600 ∈ labels3 :=
    next_screen h p2 (by decide) (by decide) rfl
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (by decide +kernel) cap3
  have p4 : b%442720643463713815200 ∈ labels4 :=
    next_screen h p3 (by decide) (by decide) rfl
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) (by decide +kernel) cap4
  have p5 : b%3099044504245996706400 ∈ labels5 :=
    next_screen h p4 (by decide) (by decide) rfl
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))) (by decide +kernel) cap5
  have p6 : b%164249358725037825439200 ∈ labels6 :=
    next_screen h p5 (by decide) (by decide) rfl
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))) (by decide +kernel) cap6
  have p7 : b%9690712164777231700912800 ∈ labels7 :=
    next_screen h p6 (by decide) (by decide) rfl
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))) (by decide +kernel) cap7
  have p8 : b%591133442051411133755680800 ∈ labels8 :=
    next_screen h p7 (by decide) (by decide) rfl
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))) (by decide +kernel) cap8
  have p9 : b%1182266884102822267511361600 ∈ labels9 :=
    next_screen h p8 (by decide) (by decide) rfl
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))) (by decide +kernel) cap9
  have p10 : b%79211881234889091923261227200 ∈ labels10 :=
    next_screen h p9 (by decide) (by decide) rfl
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))))) (by decide +kernel) cap10
  have p11 : b%5624043567677125526551547131200 ∈ labels11 :=
    next_screen h p10 (by decide) (by decide) rfl
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))))) (by decide +kernel) cap11
  have p12 : b%410555180440430163438262940577600 ∈ labels12 :=
    next_screen h p11 (by decide) (by decide) rfl
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))))))) (by decide +kernel) cap12
  have p13 : b%32433859254793982911622772305630400 ∈ labels13 :=
    next_screen h p12 (by decide) (by decide) rfl
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))))))) (by decide +kernel) cap13
  have p14 : b%97301577764381948734868316916891200 ∈ labels14 :=
    next_screen h p13 (by decide) (by decide) rfl
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))))))))) (by decide +kernel) cap14
  have p15 : b%8076030954443701744994070304101969600 ∈ labels15 :=
    next_screen h p14 (by decide) (by decide) rfl
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))))))))) (by decide +kernel) cap15
  have p16 : b%718766754945489455304472257065075294400 ∈ labels16 :=
    next_screen h p15 (by decide) (by decide) rfl
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))))))))))) (by decide +kernel) cap16
  have p17 : b%69720375229712477164533808935312303556800 ∈ labels17 :=
    next_screen h p16 (by decide) (by decide) rfl
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))))))))))) (by decide +kernel) cap17
  exact p17

theorem new_five : labels17.length=23 ∧ labels17.toFinset.card=23 ∧
    ∀ b∈labels17, b<ceiling ∧ b%period∈initial ∧
      (if b∈initial then failures b=[] else (failures b).toFinset={739,821}) :=
  by decide +kernel

theorem joint_period : fitsPeriod monitors ceiling=true := by decide +kernel

end Window.Hundred
