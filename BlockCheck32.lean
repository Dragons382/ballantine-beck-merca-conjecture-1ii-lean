module

public import BlockTools

/-! # BlockCheck32: proof of Ballantine–Beck–Merca Conjecture 1(ii). -/

@[expose] public section
open TripleFinite
namespace Block32
def b0 : List (List ℕ) := [[15, 17], [1, 1, 1, 29], [1, 1, 3, 27], [1, 1, 5, 25], [1, 1, 7, 23], [1, 3, 3, 25], [1, 1, 9, 21], [1, 1, 11, 19], [1, 1, 13, 17], [1, 1, 15, 15], [1, 3, 5, 23], [3, 3, 3, 23], [1, 3, 7, 21], [1, 5, 5, 21], [1, 3, 9, 19], [1, 3, 11, 17], [3, 3, 5, 21], [1, 3, 13, 15], [1, 5, 7, 19], [3, 3, 7, 19]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v0 : b0.all (validOddRow 32) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c0 : b0.map signature = [0, 4000000000000000880000000002524, 4000000000000001920000000013860, 4000000000000002800000000031900, 4000000000000003520000000052420, 4000000000000003840000000061956, 4000000000000004080000000071964, 4000000000000004480000000087844, 4000000000000004720000000098140, 4000000000000004800000000101700, 4000000000000005440000000137236, 4000000000000006480000000129276, 4000000000000006720000000220500, 4000000000000007600000000298300, 4000000000000007680000000296388, 4000000000000008320000000353380, 4000000000000008640000000236196, 4000000000000008640000000383796, 4000000000000009280000000470164, 4000000000000010320000000351612] := by cbv
theorem len0 : b0.length=20 := by rfl
def b1 : List (List ℕ) := [[1, 5, 9, 17], [3, 5, 5, 19], [1, 5, 11, 15], [1, 7, 7, 17], [1, 5, 13, 13], [3, 3, 9, 17], [3, 3, 11, 15], [3, 3, 13, 13], [1, 7, 9, 15], [3, 5, 7, 17], [1, 7, 11, 13], [1, 9, 9, 13], [5, 5, 5, 17], [1, 9, 11, 11], [3, 5, 9, 15], [3, 5, 11, 13], [3, 7, 7, 15], [5, 5, 7, 15], [3, 7, 9, 13], [3, 7, 11, 11]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v1 : b1.all (validOddRow 32) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c1 : b1.map signature = [4000000000000010480000000617884, 4000000000000011200000000393700, 4000000000000011200000000716500, 4000000000000011200000000724612, 4000000000000011440000000751036, 4000000000000011520000000451332, 4000000000000012240000000518076, 4000000000000012480000000541476, 4000000000000012480000000926244, 4000000000000013120000000557524, 4000000000000013120000001036660, 4000000000000013680000001142748, 4000000000000014000000000557500, 4000000000000014080000001220164, 4000000000000014400000000688500, 4000000000000015040000000760516, 4000000000000015120000000760284, 4000000000000016000000000722500, 4000000000000016320000000904212, 4000000000000016720000000955900] := by cbv
theorem len1 : b1.length=20 := by rfl
def b2 : List (List ℕ) := [[5, 5, 9, 13], [3, 9, 9, 11], [5, 5, 11, 11], [5, 7, 7, 13], [5, 7, 9, 11], [5, 9, 9, 9], [7, 7, 7, 11], [7, 7, 9, 9], [1, 1, 1, 1, 1, 27], [1, 1, 1, 1, 3, 25], [1, 1, 1, 1, 5, 23], [1, 1, 1, 3, 3, 23], [1, 1, 1, 1, 7, 21], [1, 1, 1, 1, 9, 19], [1, 1, 1, 1, 11, 17], [1, 1, 1, 3, 5, 21], [1, 1, 1, 1, 13, 15], [1, 1, 3, 3, 3, 21], [1, 1, 1, 3, 7, 19], [1, 1, 1, 5, 5, 19]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v2 : b2.all (validOddRow 32) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c2 : b2.map signature = [4000000000000017200000000840700, 4000000000000017280000001029348, 4000000000000017600000000883300, 4000000000000017920000000879844, 4000000000000018880000000972724, 4000000000000019440000001023516, 4000000000000019600000000989212, 4000000000000020160000001031940, 20000000000000002800000000007300, 20000000000000004720000000026308, 20000000000000006320000000056228, 20000000000000007360000000073300, 20000000000000007600000000089380, 20000000000000008560000000119620, 20000000000000009200000000142340, 20000000000000009520000000146308, 20000000000000009520000000154468, 20000000000000010560000000132660, 20000000000000011200000000224596, 20000000000000012080000000282884] := by cbv
theorem len2 : b2.length=20 := by rfl
def b3 : List (List ℕ) := [[1, 1, 1, 3, 9, 17], [1, 1, 3, 3, 5, 19], [1, 1, 1, 3, 11, 15], [1, 1, 1, 3, 13, 13], [1, 1, 1, 5, 7, 17], [1, 3, 3, 3, 3, 19], [1, 1, 3, 3, 7, 17], [1, 1, 1, 5, 9, 15], [1, 1, 3, 5, 5, 17], [1, 1, 1, 5, 11, 13], [1, 1, 1, 7, 7, 15], [1, 1, 3, 3, 9, 15], [1, 3, 3, 3, 5, 17], [1, 1, 3, 3, 11, 13], [1, 1, 1, 7, 9, 13], [1, 1, 1, 7, 11, 11], [1, 1, 3, 5, 7, 15], [3, 3, 3, 3, 3, 17], [1, 1, 1, 9, 9, 11], [1, 1, 5, 5, 5, 15]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v3 : b3.all (validOddRow 32) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c3 : b3.map signature = [20000000000000012400000000292036, 20000000000000013120000000226228, 20000000000000013120000000337108, 20000000000000013360000000352900, 20000000000000014000000000422948, 20000000000000014160000000191844, 20000000000000015040000000323284, 20000000000000015280000000534244, 20000000000000015920000000352900, 20000000000000015920000000595268, 20000000000000016000000000614548, 20000000000000016320000000400788, 20000000000000016960000000288052, 20000000000000016960000000443380, 20000000000000017200000000749476, 20000000000000017600000000797780, 20000000000000017920000000477940, 20000000000000018000000000241380, 20000000000000018160000000873220, 20000000000000018800000000475300] := by cbv
theorem len3 : b3.length=20 := by rfl
def b4 : List (List ℕ) := [[1, 3, 3, 3, 7, 15], [1, 1, 3, 5, 9, 13], [1, 1, 3, 5, 11, 11], [1, 3, 3, 5, 5, 15], [1, 1, 3, 7, 7, 13], [1, 3, 3, 3, 9, 13], [1, 3, 3, 3, 11, 11], [1, 1, 5, 5, 7, 13], [1, 1, 3, 7, 9, 11], [3, 3, 3, 3, 5, 15], [1, 1, 3, 9, 9, 9], [1, 1, 5, 5, 9, 11], [1, 3, 3, 5, 7, 13], [1, 1, 5, 7, 7, 11], [1, 3, 5, 5, 5, 13], [1, 3, 3, 5, 9, 11], [3, 3, 3, 3, 7, 13], [1, 1, 5, 7, 9, 9], [1, 3, 3, 7, 7, 11], [3, 3, 3, 5, 5, 13]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v4 : b4.all (validOddRow 32) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c4 : b4.map signature = [20000000000000018960000000383652, 20000000000000019120000000566788, 20000000000000019520000000598708, 20000000000000019840000000393556, 20000000000000019840000000619444, 20000000000000020160000000451764, 20000000000000020560000000476260, 20000000000000020720000000590180, 20000000000000020800000000701716, 20000000000000020880000000326916, 20000000000000021360000000752580, 20000000000000021680000000657604, 20000000000000021760000000492052, 20000000000000022400000000686708, 20000000000000022640000000480196, 20000000000000022720000000549748, 20000000000000022800000000406980, 20000000000000022960000000723748, 20000000000000023440000000583204, 20000000000000023680000000404596] := by cbv
theorem len4 : b4.length=20 := by rfl
def b5 : List (List ℕ) := [[1, 1, 7, 7, 7, 9], [3, 3, 3, 3, 9, 11], [1, 3, 3, 7, 9, 9], [1, 3, 5, 5, 7, 11], [1, 3, 5, 5, 9, 9], [1, 5, 5, 5, 5, 11], [3, 3, 3, 5, 7, 11], [1, 3, 5, 7, 7, 9], [3, 3, 3, 5, 9, 9], [3, 3, 5, 5, 5, 11], [1, 3, 7, 7, 7, 7], [1, 5, 5, 5, 7, 9], [3, 3, 3, 7, 7, 9], [1, 5, 5, 7, 7, 7], [3, 3, 5, 5, 7, 9], [3, 3, 5, 7, 7, 7], [3, 5, 5, 5, 5, 9], [3, 5, 5, 5, 7, 7], [5, 5, 5, 5, 5, 7], [1, 1, 1, 1, 1, 1, 1, 25]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v5 : b5.all (validOddRow 32) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c5 : b5.map signature = [20000000000000023680000000739540, 20000000000000023760000000453924, 20000000000000024000000000617940, 20000000000000024320000000555220, 20000000000000024880000000584068, 20000000000000025200000000532100, 20000000000000025360000000471172, 20000000000000025600000000602932, 20000000000000025920000000496692, 20000000000000026240000000455476, 20000000000000026320000000616420, 20000000000000026480000000572644, 20000000000000026640000000517860, 20000000000000027200000000584852, 20000000000000027520000000493972, 20000000000000028240000000507460, 20000000000000028400000000472900, 20000000000000029120000000484084, 20000000000000030000000000462500, 56000000000000005600000000013160] := by cbv
theorem len5 : b5.length=20 := by rfl
def b6 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 3, 23], [1, 1, 1, 1, 1, 1, 5, 21], [1, 1, 1, 1, 1, 3, 3, 21], [1, 1, 1, 1, 1, 1, 7, 19], [1, 1, 1, 1, 1, 1, 9, 17], [1, 1, 1, 1, 1, 3, 5, 19], [1, 1, 1, 1, 1, 1, 11, 15], [1, 1, 1, 1, 1, 1, 13, 13], [1, 1, 1, 1, 3, 3, 3, 19], [1, 1, 1, 1, 1, 3, 7, 17], [1, 1, 1, 1, 1, 5, 5, 17], [1, 1, 1, 1, 1, 3, 9, 15], [1, 1, 1, 1, 3, 3, 5, 17], [1, 1, 1, 1, 1, 3, 11, 13], [1, 1, 1, 1, 1, 5, 7, 15], [1, 1, 1, 3, 3, 3, 3, 17], [1, 1, 1, 1, 3, 3, 7, 15], [1, 1, 1, 1, 1, 5, 9, 13], [1, 1, 1, 1, 1, 5, 11, 11], [1, 1, 1, 1, 3, 5, 5, 15]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v6 : b6.all (validOddRow 32) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c6 : b6.map signature = [56000000000000008240000000036656, 56000000000000010400000000073160, 56000000000000011440000000080416, 56000000000000012080000000112304, 56000000000000013280000000146024, 56000000000000014000000000147680, 56000000000000014000000000168560, 56000000000000014240000000176456, 56000000000000015040000000130744, 56000000000000015920000000216944, 56000000000000016800000000259400, 56000000000000017200000000272080, 56000000000000017840000000209312, 56000000000000017840000000302336, 56000000000000018800000000368000, 56000000000000018880000000177016, 56000000000000019840000000286552, 56000000000000020000000000444680, 56000000000000020400000000472160, 56000000000000020720000000306608] := by cbv
theorem len6 : b6.length=20 := by rfl
def b7 : List (List ℕ) := [[1, 1, 1, 1, 1, 7, 7, 13], [1, 1, 1, 1, 3, 3, 9, 13], [1, 1, 1, 1, 3, 3, 11, 11], [1, 1, 1, 1, 1, 7, 9, 11], [1, 1, 1, 3, 3, 3, 5, 15], [1, 1, 1, 1, 1, 9, 9, 9], [1, 1, 1, 1, 3, 5, 7, 13], [1, 1, 3, 3, 3, 3, 3, 15], [1, 1, 1, 1, 5, 5, 5, 13], [1, 1, 1, 1, 3, 5, 9, 11], [1, 1, 1, 3, 3, 3, 7, 13], [1, 1, 1, 1, 3, 7, 7, 11], [1, 1, 1, 3, 3, 5, 5, 13], [1, 1, 1, 3, 3, 3, 9, 11], [1, 1, 1, 1, 3, 7, 9, 9], [1, 1, 1, 1, 5, 5, 7, 11], [1, 1, 3, 3, 3, 3, 5, 13], [1, 1, 1, 1, 5, 5, 9, 9], [1, 1, 1, 3, 3, 5, 7, 11], [1, 1, 1, 1, 5, 7, 7, 9]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v7 : b7.all (validOddRow 32) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c7 : b7.map signature = [56000000000000020720000000503264, 56000000000000021040000000341344, 56000000000000021440000000361016, 56000000000000021680000000581264, 56000000000000021760000000252040, 56000000000000022240000000632296, 56000000000000022640000000395792, 56000000000000022800000000211680, 56000000000000023520000000392168, 56000000000000023600000000447680, 56000000000000023680000000321256, 56000000000000024320000000485144, 56000000000000024560000000326720, 56000000000000024640000000361624, 56000000000000024880000000518896, 56000000000000025200000000464240, 56000000000000025600000000272920, 56000000000000025760000000491720, 56000000000000026240000000389192, 56000000000000026480000000513440] := by cbv
theorem len7 : b7.length=20 := by rfl
def b8 : List (List ℕ) := [[1, 3, 3, 3, 3, 3, 3, 13], [1, 1, 1, 3, 3, 5, 9, 9], [1, 1, 1, 3, 5, 5, 5, 11], [1, 1, 1, 1, 7, 7, 7, 7], [1, 1, 3, 3, 3, 3, 7, 11], [1, 1, 1, 3, 3, 7, 7, 9], [1, 1, 3, 3, 3, 3, 9, 9], [1, 1, 3, 3, 3, 5, 5, 11], [1, 1, 1, 3, 5, 5, 7, 9], [1, 1, 1, 3, 5, 7, 7, 7], [1, 3, 3, 3, 3, 3, 5, 11], [1, 1, 1, 5, 5, 5, 5, 9], [1, 1, 3, 3, 3, 5, 7, 9], [1, 1, 1, 5, 5, 5, 7, 7], [1, 1, 3, 3, 3, 7, 7, 7], [3, 3, 3, 3, 3, 3, 3, 11], [1, 1, 3, 3, 5, 5, 5, 9], [1, 3, 3, 3, 3, 3, 7, 9], [1, 1, 3, 3, 5, 5, 7, 7], [1, 3, 3, 3, 3, 5, 5, 9]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v8 : b8.all (validOddRow 32) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c8 : b8.map signature = [56000000000000026640000000230256, 56000000000000026800000000412960, 56000000000000027120000000379808, 56000000000000027200000000529400, 56000000000000027280000000324256, 56000000000000027520000000436600, 56000000000000027840000000343800, 56000000000000028160000000321400, 56000000000000028400000000418256, 56000000000000029120000000433448, 56000000000000029200000000272080, 56000000000000029280000000402344, 56000000000000029440000000356008, 56000000000000030000000000414848, 56000000000000030160000000371584, 56000000000000030240000000231336, 56000000000000030320000000345088, 56000000000000030480000000301824, 56000000000000031040000000357464, 56000000000000031360000000295384] := by cbv
theorem len8 : b8.length=20 := by rfl
def b9 : List (List ℕ) := [[1, 1, 3, 5, 5, 5, 5, 7], [1, 3, 3, 3, 3, 5, 7, 7], [3, 3, 3, 3, 3, 3, 5, 9], [1, 1, 5, 5, 5, 5, 5, 5], [1, 3, 3, 3, 5, 5, 5, 7], [3, 3, 3, 3, 3, 3, 7, 7], [1, 3, 3, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 5, 5, 7], [3, 3, 3, 3, 5, 5, 5, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 23], [1, 1, 1, 1, 1, 1, 1, 1, 3, 21], [1, 1, 1, 1, 1, 1, 1, 1, 5, 19], [1, 1, 1, 1, 1, 1, 1, 3, 3, 19], [1, 1, 1, 1, 1, 1, 1, 1, 7, 17], [1, 1, 1, 1, 1, 1, 1, 1, 9, 15], [1, 1, 1, 1, 1, 1, 1, 3, 5, 17], [1, 1, 1, 1, 1, 1, 1, 1, 11, 13], [1, 1, 1, 1, 1, 1, 3, 3, 3, 17], [1, 1, 1, 1, 1, 1, 1, 3, 7, 15], [1, 1, 1, 1, 1, 1, 1, 5, 5, 15]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v9 : b9.all (validOddRow 32) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c9 : b9.map signature = [56000000000000031920000000344240, 56000000000000032080000000307120, 56000000000000032400000000252720, 56000000000000032800000000331400, 56000000000000032960000000297352, 56000000000000033120000000263304, 56000000000000033840000000287456, 56000000000000034000000000256480, 56000000000000034880000000249016, 120000000000000009120000000019128, 120000000000000012320000000044408, 120000000000000014880000000083064, 120000000000000015920000000083288, 120000000000000016800000000122808, 120000000000000018080000000154424, 120000000000000018720000000142200, 120000000000000018720000000171768, 120000000000000019760000000123992, 120000000000000020720000000199640, 120000000000000021600000000229560] := by cbv
theorem len9 : b9.length=20 := by rfl
def b10 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 3, 9, 13], [1, 1, 1, 1, 1, 1, 1, 3, 11, 11], [1, 1, 1, 1, 1, 1, 3, 3, 5, 15], [1, 1, 1, 1, 1, 1, 1, 5, 7, 13], [1, 1, 1, 1, 1, 3, 3, 3, 3, 15], [1, 1, 1, 1, 1, 1, 1, 5, 9, 11], [1, 1, 1, 1, 1, 1, 3, 3, 7, 13], [1, 1, 1, 1, 1, 1, 1, 7, 7, 11], [1, 1, 1, 1, 1, 1, 3, 5, 5, 13], [1, 1, 1, 1, 1, 1, 3, 3, 9, 11], [1, 1, 1, 1, 1, 1, 1, 7, 9, 9], [1, 1, 1, 1, 1, 3, 3, 3, 5, 13], [1, 1, 1, 1, 1, 1, 3, 5, 7, 11], [1, 1, 1, 1, 3, 3, 3, 3, 3, 13], [1, 1, 1, 1, 1, 1, 3, 5, 9, 9], [1, 1, 1, 1, 1, 1, 5, 5, 5, 11], [1, 1, 1, 1, 1, 3, 3, 3, 7, 11], [1, 1, 1, 1, 1, 1, 3, 7, 7, 9], [1, 1, 1, 1, 1, 3, 3, 3, 9, 9], [1, 1, 1, 1, 1, 3, 3, 5, 5, 11]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v10 : b10.all (validOddRow 32) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c10 : b10.map signature = [120000000000000021920000000240248, 120000000000000022320000000254808, 120000000000000022640000000186776, 120000000000000023520000000308280, 120000000000000023680000000157816, 120000000000000024480000000353784, 120000000000000024560000000243992, 120000000000000025200000000394968, 120000000000000025440000000257016, 120000000000000025520000000277208, 120000000000000025760000000427448, 120000000000000026480000000212696, 120000000000000027120000000314520, 120000000000000027520000000179128, 120000000000000027680000000336248, 120000000000000028000000000311160, 120000000000000028160000000257912, 120000000000000028400000000362072, 120000000000000028720000000275032, 120000000000000029040000000260696] := by cbv
theorem len10 : b10.length=20 := by rfl
def b11 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 5, 5, 7, 9], [1, 1, 1, 1, 1, 1, 5, 7, 7, 7], [1, 1, 1, 1, 3, 3, 3, 3, 5, 11], [1, 1, 1, 1, 1, 3, 3, 5, 7, 9], [1, 1, 1, 1, 1, 3, 3, 7, 7, 7], [1, 1, 1, 3, 3, 3, 3, 3, 3, 11], [1, 1, 1, 1, 1, 3, 5, 5, 5, 9], [1, 1, 1, 1, 3, 3, 3, 3, 7, 9], [1, 1, 1, 1, 1, 3, 5, 5, 7, 7], [1, 1, 1, 1, 3, 3, 3, 5, 5, 9], [1, 1, 1, 1, 1, 5, 5, 5, 5, 7], [1, 1, 1, 1, 3, 3, 3, 5, 7, 7], [1, 1, 1, 3, 3, 3, 3, 3, 5, 9], [1, 1, 1, 1, 3, 3, 5, 5, 5, 7], [1, 1, 1, 3, 3, 3, 3, 3, 7, 7], [1, 1, 3, 3, 3, 3, 3, 3, 3, 9], [1, 1, 1, 1, 3, 5, 5, 5, 5, 5], [1, 1, 1, 3, 3, 3, 3, 5, 5, 7], [1, 1, 1, 3, 3, 3, 5, 5, 5, 5], [1, 1, 3, 3, 3, 3, 3, 3, 5, 7]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v11 : b11.all (validOddRow 32) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c11 : b11.map signature = [120000000000000029280000000348984, 120000000000000030000000000365592, 120000000000000030080000000218936, 120000000000000030320000000293912, 120000000000000031040000000310520, 120000000000000031120000000185368, 120000000000000031200000000287480, 120000000000000031360000000246520, 120000000000000031920000000300504, 120000000000000032240000000244184, 120000000000000032800000000291000, 120000000000000032960000000256184, 120000000000000033280000000207544, 120000000000000033840000000249752, 120000000000000034000000000218008, 120000000000000034320000000177048, 120000000000000034720000000242808, 120000000000000034880000000214136, 120000000000000035760000000209240, 120000000000000035920000000183640] := by cbv
theorem len11 : b11.length=20 := by rfl
def b12 : List (List ℕ) := [[1, 1, 3, 3, 3, 3, 3, 5, 5, 5], [1, 3, 3, 3, 3, 3, 3, 3, 3, 7], [1, 3, 3, 3, 3, 3, 3, 3, 5, 5], [3, 3, 3, 3, 3, 3, 3, 3, 3, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 21], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 19], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 17], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 17], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 7, 15], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 9, 13], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 11, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 15], [1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 15], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 7, 13], [1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 5, 13], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 9, 11], [1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 5, 13], [1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 7, 11], [1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 13], [1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 9, 9]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v12 : b12.all (validOddRow 32) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c12 : b12.map signature = [120000000000000036800000000180280, 120000000000000036960000000157752, 120000000000000037840000000155416, 120000000000000038880000000134136, 220000000000000013200000000024420, 220000000000000016800000000049260, 220000000000000019600000000086500, 220000000000000020640000000082092, 220000000000000021600000000122700, 220000000000000022800000000148260, 220000000000000023200000000157420, 220000000000000023520000000130908, 220000000000000024560000000113060, 220000000000000025440000000174972, 220000000000000026320000000195268, 220000000000000026400000000200460, 220000000000000027360000000160140, 220000000000000028000000000246940, 220000000000000028400000000135380, 220000000000000028560000000266340] := by cbv
theorem len12 : b12.length=20 := by rfl
def b13 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 7, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 7, 7, 9], [1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 9, 9], [1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 5, 11], [1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 5, 11], [1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 7, 9], [1, 1, 1, 1, 1, 1, 1, 1, 3, 7, 7, 7], [1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 11], [1, 1, 1, 1, 1, 1, 1, 1, 5, 5, 5, 9], [1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 7, 9], [1, 1, 1, 1, 1, 1, 1, 1, 5, 5, 7, 7], [1, 1, 1, 1, 1, 1, 1, 3, 3, 5, 5, 9], [1, 1, 1, 1, 1, 1, 1, 3, 3, 5, 7, 7], [1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 5, 9], [1, 1, 1, 1, 1, 1, 1, 3, 5, 5, 5, 7], [1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 7, 7], [1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 9], [1, 1, 1, 1, 1, 1, 1, 5, 5, 5, 5, 5], [1, 1, 1, 1, 1, 1, 3, 3, 3, 5, 5, 7], [1, 1, 1, 1, 1, 1, 3, 3, 5, 5, 5, 5]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v13 : b13.all (validOddRow 32) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c13 : b13.map signature = [220000000000000029040000000198372, 220000000000000029280000000294060, 220000000000000029600000000212780, 220000000000000029920000000206508, 220000000000000030960000000172020, 220000000000000031200000000237756, 220000000000000031920000000255108, 220000000000000032000000000145340, 220000000000000032080000000235524, 220000000000000032240000000196868, 220000000000000032800000000248908, 220000000000000033120000000198348, 220000000000000033840000000210324, 220000000000000034160000000167444, 220000000000000034720000000206940, 220000000000000034880000000177500, 220000000000000035200000000142300, 220000000000000035600000000202660, 220000000000000035760000000176292, 220000000000000036640000000173676] := by cbv
theorem len13 : b13.length=20 := by rfl
def b14 : List (List ℕ) := [[1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 5, 7], [1, 1, 1, 1, 1, 3, 3, 3, 3, 5, 5, 5], [1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 7], [1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 5, 5], [1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3, 5], [1, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 19], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 17], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 15], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 15], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 7, 13], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 9, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 13], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 13], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 7, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 9, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 5, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 5, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 7, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 7, 7, 7]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v14 : b14.all (validOddRow 32) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c14 : b14.map signature = [220000000000000036800000000150380, 220000000000000037680000000148916, 220000000000000037840000000128692, 220000000000000038720000000127868, 220000000000000039760000000110020, 220000000000000040800000000094860, 364000000000000017680000000028444, 364000000000000021520000000051100, 364000000000000024400000000084220, 364000000000000025440000000077196, 364000000000000026320000000113980, 364000000000000027280000000131164, 364000000000000028240000000115036, 364000000000000029280000000098796, 364000000000000029920000000145420, 364000000000000030480000000156828, 364000000000000030800000000158620, 364000000000000031840000000131116, 364000000000000032080000000187324, 364000000000000032800000000205132] := by cbv
theorem len14 : b14.length=20 := by rfl
def b15 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 7, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 5, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 7, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 5, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 5, 5, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 7, 7], [1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 5, 5, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 5, 5, 5], [1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 5, 7], [1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 5, 5, 5], [1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 7], [1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 5, 5], [1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 5], [1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 17], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 15], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 13], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 13]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v15 : b15.all (validOddRow 32) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c15 : b15.map signature = [364000000000000032880000000111036, 364000000000000033120000000152652, 364000000000000034000000000157660, 364000000000000034720000000169324, 364000000000000035040000000132204, 364000000000000035600000000168700, 364000000000000035760000000141564, 364000000000000036080000000112124, 364000000000000036640000000142732, 364000000000000037520000000142108, 364000000000000037680000000121116, 364000000000000038560000000121260, 364000000000000038720000000103340, 364000000000000039600000000103740, 364000000000000040640000000089036, 364000000000000041680000000076636, 560000000000000022400000000030800, 560000000000000026320000000050008, 560000000000000029120000000077168, 560000000000000030160000000069160] := by cbv
theorem len15 : b15.length=20 := by rfl
def b16 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 7, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 9, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 7, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 5, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 7, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 5, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 7, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 5, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 5, 5, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 5, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 5, 5, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 5, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 5], [1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 15], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 13]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v16 : b16.all (validOddRow 32) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c16 : b16.map signature = [560000000000000030800000000098840, 560000000000000031360000000106960, 560000000000000032720000000096008, 560000000000000033760000000082240, 560000000000000034000000000113656, 560000000000000034880000000121904, 560000000000000035600000000132968, 560000000000000035920000000101608, 560000000000000036640000000109984, 560000000000000036960000000086304, 560000000000000037520000000113240, 560000000000000038400000000114320, 560000000000000038560000000095632, 560000000000000039440000000097096, 560000000000000039600000000081480, 560000000000000040480000000082816, 560000000000000041520000000070968, 560000000000000042560000000061040, 816000000000000027200000000031280, 816000000000000031040000000046256] := by cbv
theorem len16 : b16.length=20 := by rfl
def rows : List (List ℕ) := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem cert : lowerCheck 32 rows=true := by
  simp only [lowerCheck,Bool.and_eq_true,rows,List.all_append,List.map_append,v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,Bool.true_and]
  cbv
theorem rlen : rows.length=340 := by simp only [rows,List.length_append,len0,len1,len2,len3,len4,len5,len6,len7,len8,len9,len10,len11,len12,len13,len14,len15,len16] <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s0 : (longSegment 32 0).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s1 : (longSegment 32 1).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s2 : (longSegment 32 2).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s3 : (longSegment 32 3).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s4 : (longSegment 32 4).length=136 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s5 : (longSegment 32 5).length=100 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s6 : (longSegment 32 6).length=22 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s7 : (longSegment 32 7).length=0 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s8 : (longSegment 32 8).length=0 := by rw [longSegment_empty 32 8 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s9 : (longSegment 32 9).length=0 := by rw [longSegment_empty 32 9 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s10 : (longSegment 32 10).length=0 := by rw [longSegment_empty 32 10 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s11 : (longSegment 32 11).length=0 := by rw [longSegment_empty 32 11 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s12 : (longSegment 32 12).length=0 := by rw [longSegment_empty 32 12 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s13 : (longSegment 32 13).length=0 := by rw [longSegment_empty 32 13 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s14 : (longSegment 32 14).length=0 := by rw [longSegment_empty 32 14 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s15 : (longSegment 32 15).length=0 := by rw [longSegment_empty 32 15 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s16 : (longSegment 32 16).length=0 := by rw [longSegment_empty 32 16 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s17 : (longSegment 32 17).length=0 := by rw [longSegment_empty 32 17 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s18 : (longSegment 32 18).length=0 := by rw [longSegment_empty 32 18 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s19 : (longSegment 32 19).length=0 := by rw [longSegment_empty 32 19 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s20 : (longSegment 32 20).length=0 := by rw [longSegment_empty 32 20 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s21 : (longSegment 32 21).length=0 := by rw [longSegment_empty 32 21 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s22 : (longSegment 32 22).length=0 := by rw [longSegment_empty 32 22 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s23 : (longSegment 32 23).length=0 := by rw [longSegment_empty 32 23 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s24 : (longSegment 32 24).length=0 := by rw [longSegment_empty 32 24 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s25 : (longSegment 32 25).length=0 := by rw [longSegment_empty 32 25 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s26 : (longSegment 32 26).length=0 := by rw [longSegment_empty 32 26 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s27 : (longSegment 32 27).length=0 := by rw [longSegment_empty 32 27 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s28 : (longSegment 32 28).length=0 := by rw [longSegment_empty 32 28 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s29 : (longSegment 32 29).length=0 := by rw [longSegment_empty 32 29 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s30 : (longSegment 32 30).length=0 := by rw [longSegment_empty 32 30 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s31 : (longSegment 32 31).length=0 := by rw [longSegment_empty 32 31 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s32 : (longSegment 32 32).length=0 := by rw [longSegment_empty 32 32 (by decide)]; rfl
theorem q0 : ((List.range 0).flatMap (longSegment 32)).length=0 := rfl
theorem q1 : ((List.range 1).flatMap (longSegment 32)).length=0 := by
  change ((List.range (0+1)).flatMap (longSegment 32)).length=_
  rw [range_count_succ,q0,s0]
theorem q2 : ((List.range 2).flatMap (longSegment 32)).length=0 := by
  change ((List.range (1+1)).flatMap (longSegment 32)).length=_
  rw [range_count_succ,q1,s1]
theorem q3 : ((List.range 3).flatMap (longSegment 32)).length=0 := by
  change ((List.range (2+1)).flatMap (longSegment 32)).length=_
  rw [range_count_succ,q2,s2]
theorem q4 : ((List.range 4).flatMap (longSegment 32)).length=0 := by
  change ((List.range (3+1)).flatMap (longSegment 32)).length=_
  rw [range_count_succ,q3,s3]
theorem q5 : ((List.range 5).flatMap (longSegment 32)).length=136 := by
  change ((List.range (4+1)).flatMap (longSegment 32)).length=_
  rw [range_count_succ,q4,s4]
theorem q6 : ((List.range 6).flatMap (longSegment 32)).length=236 := by
  change ((List.range (5+1)).flatMap (longSegment 32)).length=_
  rw [range_count_succ,q5,s5]
theorem q7 : ((List.range 7).flatMap (longSegment 32)).length=258 := by
  change ((List.range (6+1)).flatMap (longSegment 32)).length=_
  rw [range_count_succ,q6,s6]
theorem q8 : ((List.range 8).flatMap (longSegment 32)).length=258 := by
  change ((List.range (7+1)).flatMap (longSegment 32)).length=_
  rw [range_count_succ,q7,s7]
theorem q9 : ((List.range 9).flatMap (longSegment 32)).length=258 := by
  change ((List.range (8+1)).flatMap (longSegment 32)).length=_
  rw [range_count_succ,q8,s8]
theorem q10 : ((List.range 10).flatMap (longSegment 32)).length=258 := by
  change ((List.range (9+1)).flatMap (longSegment 32)).length=_
  rw [range_count_succ,q9,s9]
theorem q11 : ((List.range 11).flatMap (longSegment 32)).length=258 := by
  change ((List.range (10+1)).flatMap (longSegment 32)).length=_
  rw [range_count_succ,q10,s10]
theorem q12 : ((List.range 12).flatMap (longSegment 32)).length=258 := by
  change ((List.range (11+1)).flatMap (longSegment 32)).length=_
  rw [range_count_succ,q11,s11]
theorem q13 : ((List.range 13).flatMap (longSegment 32)).length=258 := by
  change ((List.range (12+1)).flatMap (longSegment 32)).length=_
  rw [range_count_succ,q12,s12]
theorem q14 : ((List.range 14).flatMap (longSegment 32)).length=258 := by
  change ((List.range (13+1)).flatMap (longSegment 32)).length=_
  rw [range_count_succ,q13,s13]
theorem q15 : ((List.range 15).flatMap (longSegment 32)).length=258 := by
  change ((List.range (14+1)).flatMap (longSegment 32)).length=_
  rw [range_count_succ,q14,s14]
theorem q16 : ((List.range 16).flatMap (longSegment 32)).length=258 := by
  change ((List.range (15+1)).flatMap (longSegment 32)).length=_
  rw [range_count_succ,q15,s15]
theorem q17 : ((List.range 17).flatMap (longSegment 32)).length=258 := by
  change ((List.range (16+1)).flatMap (longSegment 32)).length=_
  rw [range_count_succ,q16,s16]
theorem q18 : ((List.range 18).flatMap (longSegment 32)).length=258 := by
  change ((List.range (17+1)).flatMap (longSegment 32)).length=_
  rw [range_count_succ,q17,s17]
theorem q19 : ((List.range 19).flatMap (longSegment 32)).length=258 := by
  change ((List.range (18+1)).flatMap (longSegment 32)).length=_
  rw [range_count_succ,q18,s18]
theorem q20 : ((List.range 20).flatMap (longSegment 32)).length=258 := by
  change ((List.range (19+1)).flatMap (longSegment 32)).length=_
  rw [range_count_succ,q19,s19]
theorem q21 : ((List.range 21).flatMap (longSegment 32)).length=258 := by
  change ((List.range (20+1)).flatMap (longSegment 32)).length=_
  rw [range_count_succ,q20,s20]
theorem q22 : ((List.range 22).flatMap (longSegment 32)).length=258 := by
  change ((List.range (21+1)).flatMap (longSegment 32)).length=_
  rw [range_count_succ,q21,s21]
theorem q23 : ((List.range 23).flatMap (longSegment 32)).length=258 := by
  change ((List.range (22+1)).flatMap (longSegment 32)).length=_
  rw [range_count_succ,q22,s22]
theorem q24 : ((List.range 24).flatMap (longSegment 32)).length=258 := by
  change ((List.range (23+1)).flatMap (longSegment 32)).length=_
  rw [range_count_succ,q23,s23]
theorem q25 : ((List.range 25).flatMap (longSegment 32)).length=258 := by
  change ((List.range (24+1)).flatMap (longSegment 32)).length=_
  rw [range_count_succ,q24,s24]
theorem q26 : ((List.range 26).flatMap (longSegment 32)).length=258 := by
  change ((List.range (25+1)).flatMap (longSegment 32)).length=_
  rw [range_count_succ,q25,s25]
theorem q27 : ((List.range 27).flatMap (longSegment 32)).length=258 := by
  change ((List.range (26+1)).flatMap (longSegment 32)).length=_
  rw [range_count_succ,q26,s26]
theorem q28 : ((List.range 28).flatMap (longSegment 32)).length=258 := by
  change ((List.range (27+1)).flatMap (longSegment 32)).length=_
  rw [range_count_succ,q27,s27]
theorem q29 : ((List.range 29).flatMap (longSegment 32)).length=258 := by
  change ((List.range (28+1)).flatMap (longSegment 32)).length=_
  rw [range_count_succ,q28,s28]
theorem q30 : ((List.range 30).flatMap (longSegment 32)).length=258 := by
  change ((List.range (29+1)).flatMap (longSegment 32)).length=_
  rw [range_count_succ,q29,s29]
theorem q31 : ((List.range 31).flatMap (longSegment 32)).length=258 := by
  change ((List.range (30+1)).flatMap (longSegment 32)).length=_
  rw [range_count_succ,q30,s30]
theorem q32 : ((List.range 32).flatMap (longSegment 32)).length=258 := by
  change ((List.range (31+1)).flatMap (longSegment 32)).length=_
  rw [range_count_succ,q31,s31]
theorem q33 : ((List.range 33).flatMap (longSegment 32)).length=258 := by
  change ((List.range (32+1)).flatMap (longSegment 32)).length=_
  rw [range_count_succ,q32,s32]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem single : (singletonProducts 32).length=81 := by
  unfold singletonProducts codes
  rw [show (tuples (fun _ => True) 0 3 32 1).map List.prod = [30, 58, 84, 108, 130, 150, 168, 184, 198, 210, 220, 228, 234, 238, 240, 112, 162, 208, 250, 288, 322, 352, 378, 400, 418, 432, 442, 448, 450, 234, 300, 360, 414, 462, 504, 540, 570, 594, 612, 624, 630, 384, 460, 528, 588, 640, 684, 720, 748, 768, 780, 784, 550, 630, 700, 760, 810, 850, 880, 900, 910, 720, 798, 864, 918, 960, 990, 1008, 1014, 882, 952, 1008, 1050, 1078, 1092, 1024, 1080, 1120, 1144, 1152, 1134, 1170, 1188, 1200, 1210] from by cbv]
  have hsort : ([30, 58, 84, 108, 130, 150, 168, 184, 198, 210, 220, 228, 234, 238, 240, 112, 162, 208, 250, 288, 322, 352, 378, 400, 418, 432, 442, 448, 450, 234, 300, 360, 414, 462, 504, 540, 570, 594, 612, 624, 630, 384, 460, 528, 588, 640, 684, 720, 748, 768, 780, 784, 550, 630, 700, 760, 810, 850, 880, 900, 910, 720, 798, 864, 918, 960, 990, 1008, 1014, 882, 952, 1008, 1050, 1078, 1092, 1024, 1080, 1120, 1144, 1152, 1134, 1170, 1188, 1200, 1210] : List ℕ).mergeSort (·≤·) = [30, 58, 84, 108, 112, 130, 150, 162, 168, 184, 198, 208, 210, 220, 228, 234, 234, 238, 240, 250, 288, 300, 322, 352, 360, 378, 384, 400, 414, 418, 432, 442, 448, 450, 460, 462, 504, 528, 540, 550, 570, 588, 594, 612, 624, 630, 630, 640, 684, 700, 720, 720, 748, 760, 768, 780, 784, 798, 810, 850, 864, 880, 882, 900, 910, 918, 952, 960, 990, 1008, 1008, 1014, 1024, 1050, 1078, 1080, 1092, 1120, 1134, 1144, 1152, 1170, 1188, 1200, 1210] := by
    apply List.Perm.eq_of_pairwise (fun a b _ _ h1 h2=>Nat.le_antisymm h1 h2)
    · exact List.sortedLE_mergeSort.pairwise
    · decide
    · exact (List.mergeSort_perm _ _).trans (by decide)
  rw [hsort]
  cbv
theorem up : 1+(longStrict 32).length+(singletonProducts 32).length≤rows.length := by rw [longStrict_length,q33,single,rlen]
theorem result : Arxiv.«2408.13346».distinctCount 3 32 ≤ Arxiv.«2408.13346».oddCount 3 32 := fastSmall_sound 32 rows cert up
#print axioms result
end Block32
