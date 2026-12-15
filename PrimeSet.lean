import Residual
import Tally7
import Tally11
import Clamp13
import Clamp17
import Tally19
import Tally23
import Clamp29
import Tally29
import Clamp31
import Tally31
import Clamp37
import Clamp41
import Tally41
import Clamp43
import Tally43
import Clamp47
import Clamp53
import Tally53
import Clamp59
import Tally59
import Clamp61
import Tally61
import Clamp67
import Clamp71
import Tally71
import Clamp73
import Tally73
import Clamp79
import Clamp83
import Tally83
import Clamp89
import Tally89
import Clamp97
import Tally97
import Clamp101
import Tally101
import Clamp103
import Tally103
import Tally107
import Clamp109
import Tally109
import Tally113
import Clamp127
import Tally127
import Clamp131
import Tally131
import Clamp137
import Tally137
import Clamp139
import Tally139
import Clamp149
import Clamp151
import Clamp157
import Tally157
import Clamp163
import Tally163
import Clamp167
import Tally167
import Clamp173
import Tally173
import Clamp179
import Tally179
import Clamp181
import Clamp191
import Tally191
import Clamp193
import Tally193
import Clamp197
import Tally197

namespace PowerEight.Fan.FanPrime
open PowerEight.Fan.Lane.Weave.Num
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

theorem at7 : AtPrime 7 false := by
  apply rule (sound (by decide) (by decide) valid7)
  intro D t A c
  have small : 7<255 := by decide
  have f0 := A.found0 pass7
  have f1 := A.pass small f0 (by decide) pass7level0
  have f2 := A.pass small f1 (by decide) pass7level1
  have f3 := A.pass small f2 (by decide) pass7level2
  have f4 := A.pass small f3 (by decide) pass7level3
  have f5 := A.pass small f4 (by decide) pass7level4
  have f6 := A.pass small f5 (by decide) pass7level5
  refine ⟨A.by_tally (C:=plan7) c f6 small (by decide) (by decide) (by decide)
    haveKeys7 haveSteps7 haveCount7 (by decide),?_⟩
  intro e; cases e
#print axioms at7

theorem at11 : AtPrime 11 false := by
  apply rule (sound (by decide) (by decide) valid11)
  intro D t A c
  have small : 11<255 := by decide
  have f0 := A.found0 pass11
  have f1 := A.pass small f0 (by decide) pass11level0
  have f2 := A.pass small f1 (by decide) pass11level1
  have f3 := A.pass small f2 (by decide) pass11level2
  refine ⟨A.by_tally (C:=plan11) c f3 small (by decide) (by decide) (by decide)
    haveKeys11 haveSteps11 haveCount11 (by decide),?_⟩
  intro e; cases e
#print axioms at11

theorem at13 : AtPrime 13 true := by
  apply rule (sound (by decide) (by decide) valid13)
  intro D t A c
  have small : 13<255 := by decide
  have f0 := A.found0 pass13
  have f1 := A.pass small f0 (by decide) pass13level0
  exact (A.by_guard c f1 small (by decide) close13 (by intro e;cases e)).elim
#print axioms at13

theorem at17 : AtPrime 17 true := by
  apply rule (sound (by decide) (by decide) valid17)
  intro D t A c
  have small : 17<255 := by decide
  have f0 := A.found0 pass17
  have f1 := A.pass small f0 (by decide) pass17level0
  exact (A.by_guard c f1 small (by decide) close17 (by intro e;cases e)).elim
#print axioms at17

theorem at19 : AtPrime 19 false := by
  apply rule (sound (by decide) (by decide) valid19)
  intro D t A c
  have small : 19<255 := by decide
  have f0 := A.found0 pass19
  have f1 := A.pass small f0 (by decide) pass19level0
  have f2 := A.pass small f1 (by decide) pass19level1
  have f3 := A.pass small f2 (by decide) pass19level2
  refine ⟨A.by_tally (C:=plan19) c f3 small (by decide) (by decide) (by decide)
    haveKeys19 haveSteps19 haveCount19 (by decide),?_⟩
  intro e; cases e
#print axioms at19

theorem at23 : AtPrime 23 false := by
  apply rule (sound (by decide) (by decide) valid23)
  intro D t A c
  have small : 23<255 := by decide
  have f0 := A.found0 pass23
  have f1 := A.pass small f0 (by decide) pass23level0
  have f2 := A.pass small f1 (by decide) pass23level1
  have f3 := A.pass small f2 (by decide) pass23level2
  refine ⟨A.by_tally (C:=plan23) c f3 small (by decide) (by decide) (by decide)
    haveKeys23 haveSteps23 haveCount23 (by decide),?_⟩
  intro e; cases e
#print axioms at23

theorem at29 : AtPrime 29 true := by
  apply rule (sound (by decide) (by decide) valid29)
  intro D t A c
  have small : 29<255 := by decide
  have f0 := A.found0 pass29
  have f1 := A.pass small f0 (by decide) pass29level0
  have f2 := A.pass small f1 (by decide) pass29level1
  have f3 := A.pass small f2 (by decide) pass29level2
  have f4 := A.pass small f3 (by decide) pass29level3
  have f5 := A.pass small f4 (by decide) pass29level4
  have f6 := A.pass small f5 (by decide) pass29level5
  have f7 := A.pass small f6 (by decide) pass29level6
  refine ⟨A.by_tally (C:=plan29) c f7 small (by decide) (by decide) (by decide)
    haveKeys29 haveSteps29 haveCount29 (by decide),?_⟩
  intro _
  by_contra h
  exact A.by_guard c f7 small (by decide) close29 (fun _ => h)
#print axioms at29

theorem at31 : AtPrime 31 true := by
  apply rule (sound (by decide) (by decide) valid31)
  intro D t A c
  have small : 31<255 := by decide
  have f0 := A.found0 pass31
  have f1 := A.pass small f0 (by decide) pass31level0
  have f2 := A.pass small f1 (by decide) pass31level1
  have f3 := A.pass small f2 (by decide) pass31level2
  have f4 := A.pass small f3 (by decide) pass31level3
  refine ⟨A.by_tally (C:=plan31) c f4 small (by decide) (by decide) (by decide)
    haveKeys31 haveSteps31 haveCount31 (by decide),?_⟩
  intro _
  by_contra h
  exact A.by_guard c f4 small (by decide) close31 (fun _ => h)
#print axioms at31

theorem at37 : AtPrime 37 true := by
  apply rule (sound (by decide) (by decide) valid37)
  intro D t A c
  have small : 37<255 := by decide
  have f0 := A.found0 pass37
  have f1 := A.pass small f0 (by decide) pass37level0
  have f2 := A.pass small f1 (by decide) pass37level1
  have f3 := A.pass small f2 (by decide) pass37level2
  exact (A.by_guard c f3 small (by decide) close37 (by intro e;cases e)).elim
#print axioms at37

theorem at41 : AtPrime 41 true := by
  apply rule (sound (by decide) (by decide) valid41)
  intro D t A c
  have small : 41<255 := by decide
  have f0 := A.found0 pass41
  have f1 := A.pass small f0 (by decide) pass41level0
  have f2 := A.pass small f1 (by decide) pass41level1
  have f3 := A.pass small f2 (by decide) pass41level2
  have f4 := A.pass small f3 (by decide) pass41level3
  have f5 := A.pass small f4 (by decide) pass41level4
  have f6 := A.pass small f5 (by decide) pass41level5
  have f7 := A.pass small f6 (by decide) pass41level6
  refine ⟨A.by_tally (C:=plan41) c f7 small (by decide) (by decide) (by decide)
    haveKeys41 haveSteps41 haveCount41 (by decide),?_⟩
  intro _
  by_contra h
  exact A.by_guard c f7 small (by decide) close41 (fun _ => h)
#print axioms at41

theorem at43 : AtPrime 43 true := by
  apply rule (sound (by decide) (by decide) valid43)
  intro D t A c
  have small : 43<255 := by decide
  have f0 := A.found0 pass43
  have f1 := A.pass small f0 (by decide) pass43level0
  have f2 := A.pass small f1 (by decide) pass43level1
  have f3 := A.pass small f2 (by decide) pass43level2
  have f4 := A.pass small f3 (by decide) pass43level3
  have f5 := A.pass small f4 (by decide) pass43level4
  have f6 := A.pass small f5 (by decide) pass43level5
  refine ⟨A.by_tally (C:=plan43) c f6 small (by decide) (by decide) (by decide)
    haveKeys43 haveSteps43 haveCount43 (by decide),?_⟩
  intro _
  by_contra h
  exact A.by_guard c f6 small (by decide) close43 (fun _ => h)
#print axioms at43

theorem at47 : AtPrime 47 true := by
  apply rule (sound (by decide) (by decide) valid47)
  intro D t A c
  have small : 47<255 := by decide
  have f0 := A.found0 pass47
  have f1 := A.pass small f0 (by decide) pass47level0
  exact (A.by_guard c f1 small (by decide) close47 (by intro e;cases e)).elim
#print axioms at47

theorem at53 : AtPrime 53 true := by
  apply rule (sound (by decide) (by decide) valid53)
  intro D t A c
  have small : 53<255 := by decide
  have f0 := A.found0 pass53
  have f1 := A.pass small f0 (by decide) pass53level0
  have f2 := A.pass small f1 (by decide) pass53level1
  have f3 := A.pass small f2 (by decide) pass53level2
  refine ⟨A.by_tally (C:=plan53) c f3 small (by decide) (by decide) (by decide)
    haveKeys53 haveSteps53 haveCount53 (by decide),?_⟩
  intro _
  by_contra h
  exact A.by_guard c f3 small (by decide) close53 (fun _ => h)
#print axioms at53

theorem at59 : AtPrime 59 true := by
  apply rule (sound (by decide) (by decide) valid59)
  intro D t A c
  have small : 59<255 := by decide
  have f0 := A.found0 pass59
  have f1 := A.pass small f0 (by decide) pass59level0
  have f2 := A.pass small f1 (by decide) pass59level1
  have f3 := A.pass small f2 (by decide) pass59level2
  refine ⟨A.by_tally (C:=plan59) c f3 small (by decide) (by decide) (by decide)
    haveKeys59 haveSteps59 haveCount59 (by decide),?_⟩
  intro _
  by_contra h
  exact A.by_guard c f3 small (by decide) close59 (fun _ => h)
#print axioms at59

theorem at61 : AtPrime 61 true := by
  apply rule (sound (by decide) (by decide) valid61)
  intro D t A c
  have small : 61<255 := by decide
  have f0 := A.found0 pass61
  have f1 := A.pass small f0 (by decide) pass61level0
  have f2 := A.pass small f1 (by decide) pass61level1
  have f3 := A.pass small f2 (by decide) pass61level2
  refine ⟨A.by_tally (C:=plan61) c f3 small (by decide) (by decide) (by decide)
    haveKeys61 haveSteps61 haveCount61 (by decide),?_⟩
  intro _
  by_contra h
  exact A.by_guard c f3 small (by decide) close61 (fun _ => h)
#print axioms at61

theorem at67 : AtPrime 67 true := by
  apply rule (sound (by decide) (by decide) valid67)
  intro D t A c
  have small : 67<255 := by decide
  have f0 := A.found0 pass67
  have f1 := A.pass small f0 (by decide) pass67level0
  have f2 := A.pass small f1 (by decide) pass67level1
  exact (A.by_guard c f2 small (by decide) close67 (by intro e;cases e)).elim
#print axioms at67

theorem at71 : AtPrime 71 true := by
  apply rule (sound (by decide) (by decide) valid71)
  intro D t A c
  have small : 71<255 := by decide
  have f0 := A.found0 pass71
  have f1 := A.pass small f0 (by decide) pass71level0
  have f2 := A.pass small f1 (by decide) pass71level1
  have f3 := A.pass small f2 (by decide) pass71level2
  have f4 := A.pass small f3 (by decide) pass71level3
  have f5 := A.pass small f4 (by decide) pass71level4
  have f6 := A.pass small f5 (by decide) pass71level5
  have f7 := A.pass small f6 (by decide) pass71level6
  refine ⟨A.by_tally (C:=plan71) c f7 small (by decide) (by decide) (by decide)
    haveKeys71 haveSteps71 haveCount71 (by decide),?_⟩
  intro _
  by_contra h
  exact A.by_guard c f7 small (by decide) close71 (fun _ => h)
#print axioms at71

theorem at73 : AtPrime 73 true := by
  apply rule (sound (by decide) (by decide) valid73)
  intro D t A c
  have small : 73<255 := by decide
  have f0 := A.found0 pass73
  have f1 := A.pass small f0 (by decide) pass73level0
  have f2 := A.pass small f1 (by decide) pass73level1
  have f3 := A.pass small f2 (by decide) pass73level2
  refine ⟨A.by_tally (C:=plan73) c f3 small (by decide) (by decide) (by decide)
    haveKeys73 haveSteps73 haveCount73 (by decide),?_⟩
  intro _
  by_contra h
  exact A.by_guard c f3 small (by decide) close73 (fun _ => h)
#print axioms at73

theorem at79 : AtPrime 79 true := by
  apply rule (sound (by decide) (by decide) valid79)
  intro D t A c
  have small : 79<255 := by decide
  have f0 := A.found0 pass79
  have f1 := A.pass small f0 (by decide) pass79level0
  have f2 := A.pass small f1 (by decide) pass79level1
  have f3 := A.pass small f2 (by decide) pass79level2
  have f4 := A.pass small f3 (by decide) pass79level3
  have f5 := A.pass small f4 (by decide) pass79level4
  exact (A.by_guard c f5 small (by decide) close79 (by intro e;cases e)).elim
#print axioms at79

theorem at83 : AtPrime 83 true := by
  apply rule (sound (by decide) (by decide) valid83)
  intro D t A c
  have small : 83<255 := by decide
  have f0 := A.found0 pass83
  have f1 := A.pass small f0 (by decide) pass83level0
  have f2 := A.pass small f1 (by decide) pass83level1
  have f3 := A.pass small f2 (by decide) pass83level2
  have f4 := A.pass small f3 (by decide) pass83level3
  have f5 := A.pass small f4 (by decide) pass83level4
  have f6 := A.pass small f5 (by decide) pass83level5
  have f7 := A.pass small f6 (by decide) pass83level6
  refine ⟨A.by_tally (C:=plan83) c f7 small (by decide) (by decide) (by decide)
    haveKeys83 haveSteps83 haveCount83 (by decide),?_⟩
  intro _
  by_contra h
  exact A.by_guard c f7 small (by decide) close83 (fun _ => h)
#print axioms at83

theorem at89 : AtPrime 89 true := by
  apply rule (sound (by decide) (by decide) valid89)
  intro D t A c
  have small : 89<255 := by decide
  have f0 := A.found0 pass89
  have f1 := A.pass small f0 (by decide) pass89level0
  have f2 := A.pass small f1 (by decide) pass89level1
  have f3 := A.pass small f2 (by decide) pass89level2
  have f4 := A.pass small f3 (by decide) pass89level3
  refine ⟨A.by_tally (C:=plan89) c f4 small (by decide) (by decide) (by decide)
    haveKeys89 haveSteps89 haveCount89 (by decide),?_⟩
  intro _
  by_contra h
  exact A.by_guard c f4 small (by decide) close89 (fun _ => h)
#print axioms at89

theorem at97 : AtPrime 97 true := by
  apply rule (sound (by decide) (by decide) valid97)
  intro D t A c
  have small : 97<255 := by decide
  have f0 := A.found0 pass97
  have f1 := A.pass small f0 (by decide) pass97level0
  have f2 := A.pass small f1 (by decide) pass97level1
  have f3 := A.pass small f2 (by decide) pass97level2
  have f4 := A.pass small f3 (by decide) pass97level3
  have f5 := A.pass small f4 (by decide) pass97level4
  refine ⟨A.by_tally (C:=plan97) c f5 small (by decide) (by decide) (by decide)
    haveKeys97 haveSteps97 haveCount97 (by decide),?_⟩
  intro _
  by_contra h
  exact A.by_guard c f5 small (by decide) close97 (fun _ => h)
#print axioms at97

theorem at101 : AtPrime 101 true := by
  apply rule (sound (by decide) (by decide) valid101)
  intro D t A c
  have small : 101<255 := by decide
  have f0 := A.found0 pass101
  have f1 := A.pass small f0 (by decide) pass101level0
  have f2 := A.pass small f1 (by decide) pass101level1
  refine ⟨A.by_tally (C:=plan101) c f2 small (by decide) (by decide) (by decide)
    haveKeys101 haveSteps101 haveCount101 (by decide),?_⟩
  intro _
  by_contra h
  exact A.by_guard c f2 small (by decide) close101 (fun _ => h)
#print axioms at101

theorem at103 : AtPrime 103 true := by
  apply rule (sound (by decide) (by decide) valid103)
  intro D t A c
  have small : 103<255 := by decide
  have f0 := A.found0 pass103
  have f1 := A.pass small f0 (by decide) pass103level0
  have f2 := A.pass small f1 (by decide) pass103level1
  have f3 := A.pass small f2 (by decide) pass103level2
  have f4 := A.pass small f3 (by decide) pass103level3
  refine ⟨A.by_tally (C:=plan103) c f4 small (by decide) (by decide) (by decide)
    haveKeys103 haveSteps103 haveCount103 (by decide),?_⟩
  intro _
  by_contra h
  exact A.by_guard c f4 small (by decide) close103 (fun _ => h)
#print axioms at103

theorem at107 : AtPrime 107 false := by
  apply rule (sound (by decide) (by decide) valid107)
  intro D t A c
  have small : 107<255 := by decide
  have f0 := A.found0 pass107
  have f1 := A.pass small f0 (by decide) pass107level0
  have f2 := A.pass small f1 (by decide) pass107level1
  have f3 := A.pass small f2 (by decide) pass107level2
  have f4 := A.pass small f3 (by decide) pass107level3
  have f5 := A.pass small f4 (by decide) pass107level4
  have f6 := A.pass small f5 (by decide) pass107level5
  refine ⟨A.by_tally (C:=plan107) c f6 small (by decide) (by decide) (by decide)
    haveKeys107 haveSteps107 haveCount107 (by decide),?_⟩
  intro e; cases e
#print axioms at107

theorem at109 : AtPrime 109 true := by
  apply rule (sound (by decide) (by decide) valid109)
  intro D t A c
  have small : 109<255 := by decide
  have f0 := A.found0 pass109
  have f1 := A.pass small f0 (by decide) pass109level0
  have f2 := A.pass small f1 (by decide) pass109level1
  have f3 := A.pass small f2 (by decide) pass109level2
  refine ⟨A.by_tally (C:=plan109) c f3 small (by decide) (by decide) (by decide)
    haveKeys109 haveSteps109 haveCount109 (by decide),?_⟩
  intro _
  by_contra h
  exact A.by_guard c f3 small (by decide) close109 (fun _ => h)
#print axioms at109

theorem at113 : AtPrime 113 false := by
  apply rule (sound (by decide) (by decide) valid113)
  intro D t A c
  have small : 113<255 := by decide
  have f0 := A.found0 pass113
  have f1 := A.pass small f0 (by decide) pass113level0
  have f2 := A.pass small f1 (by decide) pass113level1
  have f3 := A.pass small f2 (by decide) pass113level2
  have f4 := A.pass small f3 (by decide) pass113level3
  have f5 := A.pass small f4 (by decide) pass113level4
  have f6 := A.pass small f5 (by decide) pass113level5
  have f7 := A.pass small f6 (by decide) pass113level6
  refine ⟨A.by_tally (C:=plan113) c f7 small (by decide) (by decide) (by decide)
    haveKeys113 haveSteps113 haveCount113 (by decide),?_⟩
  intro e; cases e
#print axioms at113

theorem at127 : AtPrime 127 true := by
  apply rule (sound (by decide) (by decide) valid127)
  intro D t A c
  have small : 127<255 := by decide
  have f0 := A.found0 pass127
  have f1 := A.pass small f0 (by decide) pass127level0
  have f2 := A.pass small f1 (by decide) pass127level1
  have f3 := A.pass small f2 (by decide) pass127level2
  have f4 := A.pass small f3 (by decide) pass127level3
  refine ⟨A.by_tally (C:=plan127) c f4 small (by decide) (by decide) (by decide)
    haveKeys127 haveSteps127 haveCount127 (by decide),?_⟩
  intro _
  by_contra h
  exact A.by_guard c f4 small (by decide) close127 (fun _ => h)
#print axioms at127

theorem at131 : AtPrime 131 true := by
  apply rule (sound (by decide) (by decide) valid131)
  intro D t A c
  have small : 131<255 := by decide
  have f0 := A.found0 pass131
  have f1 := A.pass small f0 (by decide) pass131level0
  have f2 := A.pass small f1 (by decide) pass131level1
  have f3 := A.pass small f2 (by decide) pass131level2
  refine ⟨A.by_tally (C:=plan131) c f3 small (by decide) (by decide) (by decide)
    haveKeys131 haveSteps131 haveCount131 (by decide),?_⟩
  intro _
  by_contra h
  exact A.by_guard c f3 small (by decide) close131 (fun _ => h)
#print axioms at131

theorem at137 : AtPrime 137 true := by
  apply rule (sound (by decide) (by decide) valid137)
  intro D t A c
  have small : 137<255 := by decide
  have f0 := A.found0 pass137
  have f1 := A.pass small f0 (by decide) pass137level0
  have f2 := A.pass small f1 (by decide) pass137level1
  have f3 := A.pass small f2 (by decide) pass137level2
  have f4 := A.pass small f3 (by decide) pass137level3
  have f5 := A.pass small f4 (by decide) pass137level4
  have f6 := A.pass small f5 (by decide) pass137level5
  refine ⟨A.by_tally (C:=plan137) c f6 small (by decide) (by decide) (by decide)
    haveKeys137 haveSteps137 haveCount137 (by decide),?_⟩
  intro _
  by_contra h
  exact A.by_guard c f6 small (by decide) close137 (fun _ => h)
#print axioms at137

theorem at139 : AtPrime 139 true := by
  apply rule (sound (by decide) (by decide) valid139)
  intro D t A c
  have small : 139<255 := by decide
  have f0 := A.found0 pass139
  have f1 := A.pass small f0 (by decide) pass139level0
  have f2 := A.pass small f1 (by decide) pass139level1
  have f3 := A.pass small f2 (by decide) pass139level2
  have f4 := A.pass small f3 (by decide) pass139level3
  refine ⟨A.by_tally (C:=plan139) c f4 small (by decide) (by decide) (by decide)
    haveKeys139 haveSteps139 haveCount139 (by decide),?_⟩
  intro _
  by_contra h
  exact A.by_guard c f4 small (by decide) close139 (fun _ => h)
#print axioms at139

theorem at149 : AtPrime 149 true := by
  apply rule (sound (by decide) (by decide) valid149)
  intro D t A c
  have small : 149<255 := by decide
  have f0 := A.found0 pass149
  have f1 := A.pass small f0 (by decide) pass149level0
  have f2 := A.pass small f1 (by decide) pass149level1
  have f3 := A.pass small f2 (by decide) pass149level2
  have f4 := A.pass small f3 (by decide) pass149level3
  have f5 := A.pass small f4 (by decide) pass149level4
  have f6 := A.pass small f5 (by decide) pass149level5
  exact (A.by_guard c f6 small (by decide) close149 (by intro e;cases e)).elim
#print axioms at149

theorem at151 : AtPrime 151 true := by
  apply rule (sound (by decide) (by decide) valid151)
  intro D t A c
  have small : 151<255 := by decide
  have f0 := A.found0 pass151
  have f1 := A.pass small f0 (by decide) pass151level0
  have f2 := A.pass small f1 (by decide) pass151level1
  exact (A.by_guard c f2 small (by decide) close151 (by intro e;cases e)).elim
#print axioms at151

theorem at157 : AtPrime 157 true := by
  apply rule (sound (by decide) (by decide) valid157)
  intro D t A c
  have small : 157<255 := by decide
  have f0 := A.found0 pass157
  have f1 := A.pass small f0 (by decide) pass157level0
  have f2 := A.pass small f1 (by decide) pass157level1
  have f3 := A.pass small f2 (by decide) pass157level2
  have f4 := A.pass small f3 (by decide) pass157level3
  refine ⟨A.by_tally (C:=plan157) c f4 small (by decide) (by decide) (by decide)
    haveKeys157 haveSteps157 haveCount157 (by decide),?_⟩
  intro _
  by_contra h
  exact A.by_guard c f4 small (by decide) close157 (fun _ => h)
#print axioms at157

theorem at163 : AtPrime 163 true := by
  apply rule (sound (by decide) (by decide) valid163)
  intro D t A c
  have small : 163<255 := by decide
  have f0 := A.found0 pass163
  have f1 := A.pass small f0 (by decide) pass163level0
  have f2 := A.pass small f1 (by decide) pass163level1
  have f3 := A.pass small f2 (by decide) pass163level2
  have f4 := A.pass small f3 (by decide) pass163level3
  have f5 := A.pass small f4 (by decide) pass163level4
  have f6 := A.pass small f5 (by decide) pass163level5
  have f7 := A.pass small f6 (by decide) pass163level6
  have f8 := A.pass small f7 (by decide) pass163level7
  refine ⟨A.by_tally (C:=plan163) c f8 small (by decide) (by decide) (by decide)
    haveKeys163 haveSteps163 haveCount163 (by decide),?_⟩
  intro _
  by_contra h
  exact A.by_guard c f8 small (by decide) close163 (fun _ => h)
#print axioms at163

theorem at167 : AtPrime 167 true := by
  apply rule (sound (by decide) (by decide) valid167)
  intro D t A c
  have small : 167<255 := by decide
  have f0 := A.found0 pass167
  have f1 := A.pass small f0 (by decide) pass167level0
  have f2 := A.pass small f1 (by decide) pass167level1
  have f3 := A.pass small f2 (by decide) pass167level2
  have f4 := A.pass small f3 (by decide) pass167level3
  have f5 := A.pass small f4 (by decide) pass167level4
  refine ⟨A.by_tally (C:=plan167) c f5 small (by decide) (by decide) (by decide)
    haveKeys167 haveSteps167 haveCount167 (by decide),?_⟩
  intro _
  by_contra h
  exact A.by_guard c f5 small (by decide) close167 (fun _ => h)
#print axioms at167

theorem at173 : AtPrime 173 true := by
  apply rule (sound (by decide) (by decide) valid173)
  intro D t A c
  have small : 173<255 := by decide
  have f0 := A.found0 pass173
  have f1 := A.pass small f0 (by decide) pass173level0
  have f2 := A.pass small f1 (by decide) pass173level1
  have f3 := A.pass small f2 (by decide) pass173level2
  refine ⟨A.by_tally (C:=plan173) c f3 small (by decide) (by decide) (by decide)
    haveKeys173 haveSteps173 haveCount173 (by decide),?_⟩
  intro _
  by_contra h
  exact A.by_guard c f3 small (by decide) close173 (fun _ => h)
#print axioms at173

theorem at179 : AtPrime 179 true := by
  apply rule (sound (by decide) (by decide) valid179)
  intro D t A c
  have small : 179<255 := by decide
  have f0 := A.found0 pass179
  have f1 := A.pass small f0 (by decide) pass179level0
  have f2 := A.pass small f1 (by decide) pass179level1
  have f3 := A.pass small f2 (by decide) pass179level2
  have f4 := A.pass small f3 (by decide) pass179level3
  refine ⟨A.by_tally (C:=plan179) c f4 small (by decide) (by decide) (by decide)
    haveKeys179 haveSteps179 haveCount179 (by decide),?_⟩
  intro _
  by_contra h
  exact A.by_guard c f4 small (by decide) close179 (fun _ => h)
#print axioms at179

theorem at181 : AtPrime 181 true := by
  apply rule (sound (by decide) (by decide) valid181)
  intro D t A c
  have small : 181<255 := by decide
  have f0 := A.found0 pass181
  have f1 := A.pass small f0 (by decide) pass181level0
  have f2 := A.pass small f1 (by decide) pass181level1
  have f3 := A.pass small f2 (by decide) pass181level2
  have f4 := A.pass small f3 (by decide) pass181level3
  exact (A.by_guard c f4 small (by decide) close181 (by intro e;cases e)).elim
#print axioms at181

theorem at191 : AtPrime 191 true := by
  apply rule (sound (by decide) (by decide) valid191)
  intro D t A c
  have small : 191<255 := by decide
  have f0 := A.found0 pass191
  have f1 := A.pass small f0 (by decide) pass191level0
  have f2 := A.pass small f1 (by decide) pass191level1
  have f3 := A.pass small f2 (by decide) pass191level2
  have f4 := A.pass small f3 (by decide) pass191level3
  have f5 := A.pass small f4 (by decide) pass191level4
  refine ⟨A.by_tally (C:=plan191) c f5 small (by decide) (by decide) (by decide)
    haveKeys191 haveSteps191 haveCount191 (by decide),?_⟩
  intro _
  by_contra h
  exact A.by_guard c f5 small (by decide) close191 (fun _ => h)
#print axioms at191

theorem at193 : AtPrime 193 true := by
  apply rule (sound (by decide) (by decide) valid193)
  intro D t A c
  have small : 193<255 := by decide
  have f0 := A.found0 pass193
  have f1 := A.pass small f0 (by decide) pass193level0
  have f2 := A.pass small f1 (by decide) pass193level1
  have f3 := A.pass small f2 (by decide) pass193level2
  refine ⟨A.by_tally (C:=plan193) c f3 small (by decide) (by decide) (by decide)
    haveKeys193 haveSteps193 haveCount193 (by decide),?_⟩
  intro _
  by_contra h
  exact A.by_guard c f3 small (by decide) close193 (fun _ => h)
#print axioms at193

theorem at197 : AtPrime 197 true := by
  apply rule (sound (by decide) (by decide) valid197)
  intro D t A c
  have small : 197<255 := by decide
  have f0 := A.found0 pass197
  have f1 := A.pass small f0 (by decide) pass197level0
  have f2 := A.pass small f1 (by decide) pass197level1
  have f3 := A.pass small f2 (by decide) pass197level2
  refine ⟨A.by_tally (C:=plan197) c f3 small (by decide) (by decide) (by decide)
    haveKeys197 haveSteps197 haveCount197 (by decide),?_⟩
  intro _
  by_contra h
  exact A.by_guard c f3 small (by decide) close197 (fun _ => h)
#print axioms at197

end PowerEight.Fan.FanPrime
namespace PowerEight.Fan.FanPrime

theorem all_tables : Ready := by
  intro p hp
  simp only [tables,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact at7
  · exact at11
  · exact at13
  · exact at17
  · exact at19
  · exact at23
  · exact at29
  · exact at31
  · exact at37
  · exact at41
  · exact at43
  · exact at47
  · exact at53
  · exact at59
  · exact at61
  · exact at67
  · exact at71
  · exact at73
  · exact at79
  · exact at83
  · exact at89
  · exact at97
  · exact at101
  · exact at103
  · exact at107
  · exact at109
  · exact at113
  · exact at127
  · exact at131
  · exact at137
  · exact at139
  · exact at149
  · exact at151
  · exact at157
  · exact at163
  · exact at167
  · exact at173
  · exact at179
  · exact at181
  · exact at191
  · exact at193
  · exact at197
#print axioms all_tables
end PowerEight.Fan.FanPrime
