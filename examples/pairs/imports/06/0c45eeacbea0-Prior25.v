(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 91 91 84 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 149 145 true 81 1406084620274436862378048))) (fork
    (finish (stop 148 145 true 80 1150098064091202143125536))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 150 150 true 81 1686444046497418045292560))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 151 147 true 81 1832701263502417527308336))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 155 155 true 83 5681806900992837135579144))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 150 148 true 80 868915432848014719320136))) (fork
    (finish (stop 154 152 true 82 2716642796295115600035880))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 153 154 true 82 3008200343307477713944600))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 150 146 true 80 1193257616367022124302392))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 77 78 false 80 0)) (fork (fork
    (finish (stop 80 83 false 80 0))
    (finish (stop 151 156 true 80 991688844777981898592900)))
    (finish (stop 79 80 false 80 0))))
    (finish (stop 159 157 true 84 10245174084585695291113540))) (fork
    (finish (stop 153 151 true 81 2059340959677869767786532))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 150 152 true 80 958388163021416674885652))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 153 151 true 81 1965975440598462669783092))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 150 151 true 80 1018263202192409077481484))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 149 true 80 76))) (fork
    (finish (stop 155 151 true 82 2658311932187184499523628))
    (finish (stop 78 77 false 80 0)))) (fork (fork
    (finish (stop 155 150 true 82 2629329888511440659152924))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 151 147 true 80 1020695243086496910016572))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 77 76 false 80 0))
    (finish (stop 151 150 true 80 888985490400210711478338))) (fork (fork (fork (fork
    (finish (stop 157 162 true 82 2496817096113534900633634))
    (finish (stop 156 162 true 81 1701469533665759477301794)))
    (finish (stop 82 88 false 80 0)))
    (finish (stop 81 82 false 80 0)))
    (finish (stop 80 80 false 80 0)))) (fork (fork (fork
    (finish (stop 155 157 true 82 2431156956665860438622226))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 151 true 80 969371248955463225573426))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 151 152 true 80 1147309493049144045273098))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 74))) (fork
    (finish (stop 156 155 true 82 2468700101371862727000106))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 152 149 true 80 1175243060156438499295258))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 155 true 82 2750206627205283340877882))
    (finish (stop 79 77 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 153 154 true 81 1979080259559926179968518))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 154 154 true 81 1690607200867332986503238))) (fork
    (finish (stop 152 151 true 80 1149926510759505049944102))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 151 153 true 80 875396052949352929296406))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 160 158 true 84 10392001520501138770624566))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 153 true 81 1783833962261701546999822))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 152 150 true 80 991582790648472025432110))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 154 151 true 81 1488132767378369434091550))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 152 true 82 3086951940270851205627966))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 77 77 false 80 0))
    (finish (stop 153 153 true 81 1731927907592442382123073))) (fork
    (finish (stop 152 150 true 80 964546442481389254213665))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 159 164 true 82 2668177356252183802675217)) (fork (fork (fork (fork (fork (fork
    (finish (stop 89 101 false 80 0))
    (finish (stop 158 175 true 81 1724693336747585671520401)))
    (finish (stop 88 97 false 80 0)))
    (finish (stop 87 96 false 80 0)))
    (finish (stop 86 94 false 80 0)))
    (finish (stop 85 93 false 80 0)))
    (finish (stop 84 90 false 80 0))))
    (finish (stop 155 158 true 80 81))) (fork
    (finish (stop 158 158 true 82 2673695846834213694210097))
    (finish (stop 81 84 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 156 158 true 82 2536506305633657382731785))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 155 true 80 73))) (fork
    (finish (stop 157 157 true 82 2671133114139392648151081))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 160 161 true 84 10108637344020295262928921))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 153 154 true 80 884253900545304211488825))
    (finish (stop 80 78 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 154 156 true 81 1548346852065201632020229))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 159 159 true 83 5189880764673740089851973))) (fork
    (finish (stop 153 153 true 80 997887855892746205134885))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 154 156 true 81 1352198633191541865185301))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 157 157 true 82 3207452125398221182730293))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 158 160 true 83 5438706509492951065296909))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 153 true 80 77))) (fork
    (finish (stop 161 160 true 84 10478238294893676063621165))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 153 151 true 80 1066570729108787425181725))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 152 true 81 1992691081818400603766845))
    (finish (stop 80 78 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 79 80 false 80 0)) (fork (fork
    (finish (stop 155 160 true 81 1342037524850517299167299))
    (finish (stop 158 161 true 82 3184787076633795302529347)))
    (finish (stop 81 83 false 80 0)))) (fork
    (finish (stop 153 152 true 80 1076925970998168033165347))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 154 155 true 81 1243965088965536698597395))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 155 true 81 1808362784295392326451251))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 160 161 true 84 10355585441456979495747595))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 75))) (fork
    (finish (stop 159 158 true 83 5583594164756197299716139))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 158 159 true 83 5662854545961655912628251))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 153 150 true 80 923849836699521764032571))
    (finish (stop 80 78 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 152 154 true 80 971365774092028844350471))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 157 156 true 82 2550077900749608415395911))) (fork
    (finish (stop 159 158 true 83 5098620055563284238041127))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 156 157 true 82 2711564644541749792866327))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 159 158 true 83 5436906879172307729776695))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 156 156 true 82 2794085003354360095178767))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 79))) (fork
    (finish (stop 155 153 true 81 2002674778565945830932527))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 157 153 true 82 2690742533073179626176543))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 152 true 81 1307505219944533018542143))
    (finish (stop 80 78 false 80 0))))))))).

Theorem result : confirms 862346668373792835760200 0 data=true.
Proof. vm_compute;reflexivity. Qed.
