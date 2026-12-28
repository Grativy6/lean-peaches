(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 97 97 88 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 147 143 true 80 982252228436886204448832))) (fork
    (finish (stop 152 149 true 82 2962478192102838816997408))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 148 149 true 80 977938426269821455826960))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 151 147 true 81 1353992167931785695461424))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 151 150 true 81 1935215248687826752456712))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 150 148 true 80 72))) (fork
    (finish (stop 158 155 true 84 10185363493040785668964392))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 153 154 true 82 3083083482841337317818392))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 154 152 true 82 2567639201107779908534328))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 77 77 false 80 0)) (fork
    (finish (stop 151 152 true 80 1171146887751672012996676))
    (finish (stop 152 154 true 80 905722157947146273629380)))) (fork
    (finish (stop 151 149 true 80 1146066757039217363124260))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 154 155 true 82 3150442361816251222720532))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 153 151 true 81 1464150358932456103477300))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 153 true 81 1684588658916991250710540))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 149 true 80 76))) (fork
    (finish (stop 153 150 true 81 1550553635554973190193196))
    (finish (stop 78 77 false 80 0)))) (fork (fork
    (finish (stop 153 149 true 81 1435108695734330423509020))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 151 147 true 80 1193578128545302827761724))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 75 73 false 80 0))
    (finish (stop 151 148 true 81 1586715138244200791801922))) (fork
    (finish (stop 152 149 true 81 1273468608289973041365026))
    (finish (stop 77 74 false 80 0)))) (fork (fork (fork
    (finish (stop 166 167 true 88 155356305403379932169502738))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 151 149 true 80 1148493133107652076765234))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 162 165 true 85 19899989854150847919780874))
    (finish (stop 80 82 false 80 0)))
    (finish (stop 153 152 true 80 74))) (fork
    (finish (stop 153 151 true 80 885747008409872115957802))
    (finish (stop 80 80 false 80 0)))) (fork (fork (fork
    (finish (stop 155 159 true 81 1274495991119787929370650))
    (finish (stop 81 81 false 80 0)))
    (finish (stop 81 80 false 80 0))) (fork
    (finish (stop 159 160 true 82 3232220049851313924603962)) (fork
    (finish (stop 83 85 false 80 0))
    (finish (stop 158 162 true 81 1638124235729213834708474))))))) (fork (fork (fork (fork (fork
    (finish (stop 78 80 false 80 0)) (fork
    (finish (stop 80 82 false 80 0))
    (finish (stop 152 156 true 80 933828911864758301717894))))
    (finish (stop 160 159 true 84 10124753739272519338164294))) (fork
    (finish (stop 154 153 true 81 1515862630497994477142054))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 157 157 true 83 5480680618595022708670486))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 153 true 81 1837286486369434486177846))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 159 160 true 84 10354633140931918284095502))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 154 152 true 81 1315691672084920431280174))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 156 152 true 82 2897531592323082202644510))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 152 true 82 3166346726764097115783230))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 74 71 false 80 0))
    (finish (stop 148 144 true 80 982252228436886204448833))) (fork
    (finish (stop 151 147 true 81 1226259677079266752725025))
    (finish (stop 76 72 false 80 0)))) (fork (fork (fork
    (finish (stop 149 150 true 80 865295163455467040014353))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 154 151 true 82 3141453998558130682724401))
    (finish (stop 77 74 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 155 true 82 2902262236678519844743177))
    (finish (stop 78 78 false 80 0)))
    (finish (stop 151 149 true 80 73))) (fork
    (finish (stop 155 153 true 82 2859355718355002513686569))
    (finish (stop 78 76 false 80 0)))) (fork (fork (fork
    (finish (stop 156 156 true 83 4924859390989782453583897))
    (finish (stop 78 76 false 80 0)))
    (finish (stop 78 75 false 80 0))) (fork
    (finish (stop 151 147 true 80 1143255410712223170953273))
    (finish (stop 78 75 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 78 78 false 80 0)) (fork (fork (fork
    (finish (stop 158 163 true 83 5109600534464956121219141))
    (finish (stop 153 159 true 80 958986194258492409197125)))
    (finish (stop 81 85 false 80 0)))
    (finish (stop 80 81 false 80 0)))) (fork
    (finish (stop 154 152 true 81 1653892588337806836760613))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 157 159 true 83 5513889485703246612791317))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 152 true 81 1910773703073074912428085))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 154 true 81 2018885968588390232506381))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 150 true 80 77))) (fork
    (finish (stop 154 151 true 81 1317006056854473997811757))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 156 151 true 82 2797027648460100114317341))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 151 true 82 2442644063264323986784317))
    (finish (stop 79 77 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 76 74 false 80 0))
    (finish (stop 150 147 true 80 982252228436886204448835))) (fork
    (finish (stop 155 153 true 82 2484717926591709027762211))
    (finish (stop 78 75 false 80 0)))) (fork (fork (fork
    (finish (stop 155 157 true 82 2891878675076312511545363))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 151 true 81 1568324887324216975687731))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 153 true 80 887291233356255485929483))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 75))) (fork
    (finish (stop 153 151 true 80 1200253782650999699144747))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 153 150 true 80 1081350549931147399266331))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 153 150 true 80 913040044672327966785595))
    (finish (stop 80 78 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 80 81 false 80 0))
    (finish (stop 156 156 true 81 1284483683340543498125383))) (fork
    (finish (stop 155 156 true 80 1039707242100804624056359))
    (finish (stop 82 82 false 80 0)))) (fork (fork (fork
    (finish (stop 159 166 true 81 1970381131774502147457047))
    (finish (stop 85 88 false 80 0))) (fork
    (finish (stop 86 88 false 80 0))
    (finish (stop 161 167 true 81 1297659102337304858660055)))) (fork
    (finish (stop 157 159 true 80 1007831521398846014881847))
    (finish (stop 84 85 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 161 167 true 82 2646251473367530206860303))
    (finish (stop 85 90 false 80 0)))
    (finish (stop 158 160 true 80 79))) (fork
    (finish (stop 160 163 true 81 1516702764243700200505391))
    (finish (stop 85 88 false 80 0)))) (fork (fork (fork
    (finish (stop 164 172 true 82 3131975085021589162426399))
    (finish (stop 88 94 false 80 0))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 161 182 true 80 95))
    (finish (stop 164 184 true 81 1724693336747585671520351)))
    (finish (stop 94 103 false 80 0)))
    (finish (stop 93 102 false 80 0)))
    (finish (stop 92 100 false 80 0)))
    (finish (stop 91 99 false 80 0)))
    (finish (stop 90 96 false 80 0)))
    (finish (stop 89 95 false 80 0)))) (fork
    (finish (stop 161 167 true 80 870843117603717367463999)) (fork
    (finish (stop 89 95 false 80 0))
    (finish (stop 162 169 true 80 1208925819614629174706175)))))))))).

Theorem result : confirms 862346668373792835760175 0 data=true.
Proof. vm_compute;reflexivity. Qed.
