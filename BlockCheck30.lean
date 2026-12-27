module

public import BlockTools

/-! # BlockCheck30: proof of Ballantine–Beck–Merca Conjecture 1(ii). -/

@[expose] public section
open TripleFinite
namespace Block30
def b0 : List (List ℕ) := [[15, 15], [1, 1, 1, 27], [1, 1, 3, 25], [1, 1, 5, 23], [1, 1, 7, 21], [1, 3, 3, 23], [1, 1, 9, 19], [1, 1, 11, 17], [1, 1, 13, 15], [1, 3, 5, 21], [3, 3, 3, 21], [1, 3, 7, 19], [1, 3, 9, 17], [1, 5, 5, 19], [1, 3, 11, 15], [1, 3, 13, 13], [3, 3, 5, 19], [1, 5, 7, 17], [3, 3, 7, 17], [1, 5, 9, 15]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v0 : b0.all (validOddRow 30) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c0 : b0.map signature = [0, 4000000000000000820000000002188, 4000000000000001780000000011884, 4000000000000002580000000027004, 4000000000000003220000000043708, 4000000000000003540000000052452, 4000000000000003700000000058924, 4000000000000004020000000070348, 4000000000000004180000000076444, 4000000000000004980000000114444, 4000000000000005940000000107892, 4000000000000006100000000180580, 4000000000000006900000000237420, 4000000000000006900000000244300, 4000000000000007380000000275364, 4000000000000007540000000288652, 4000000000000007860000000193716, 4000000000000008340000000376636, 4000000000000009300000000282276, 4000000000000009300000000481500] := by cbv
theorem len0 : b0.length=20 := by rfl
def b1 : List (List ℕ) := [[1, 5, 11, 13], [1, 7, 7, 15], [3, 5, 5, 17], [3, 3, 9, 15], [3, 3, 11, 13], [1, 7, 9, 13], [1, 7, 11, 11], [3, 5, 7, 15], [1, 9, 9, 11], [5, 5, 5, 15], [3, 5, 9, 13], [3, 5, 11, 11], [3, 7, 7, 13], [5, 5, 7, 13], [3, 7, 9, 11], [3, 9, 9, 9], [5, 5, 9, 11], [5, 7, 7, 11], [5, 7, 9, 9], [7, 7, 7, 9]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v1 : b1.all (validOddRow 30) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c1 : b1.map signature = [4000000000000009780000000538924, 4000000000000009940000000564676, 4000000000000010100000000316300, 4000000000000010260000000352836, 4000000000000010740000000391572, 4000000000000010900000000696700, 4000000000000011220000000743908, 4000000000000011700000000436500, 4000000000000011700000000820044, 4000000000000012500000000437500, 4000000000000012660000000521676, 4000000000000012980000000552244, 4000000000000013300000000576436, 4000000000000014100000000550300, 4000000000000014100000000657540, 4000000000000014580000000708588, 4000000000000014900000000616300, 4000000000000015540000000646996, 4000000000000016020000000683964, 4000000000000016660000000701092] := by cbv
theorem len1 : b1.length=20 := by rfl
def b2 : List (List ℕ) := [[1, 1, 1, 1, 1, 25], [1, 1, 1, 1, 3, 23], [1, 1, 1, 1, 5, 21], [1, 1, 1, 3, 3, 21], [1, 1, 1, 1, 7, 19], [1, 1, 1, 1, 9, 17], [1, 1, 1, 1, 11, 15], [1, 1, 1, 1, 13, 13], [1, 1, 1, 3, 5, 19], [1, 1, 3, 3, 3, 19], [1, 1, 1, 3, 7, 17], [1, 1, 1, 5, 5, 17], [1, 1, 1, 3, 9, 15], [1, 1, 1, 3, 11, 13], [1, 1, 3, 3, 5, 17], [1, 1, 1, 5, 7, 15], [1, 3, 3, 3, 3, 17], [1, 1, 3, 3, 7, 15], [1, 1, 1, 5, 9, 13], [1, 1, 1, 5, 11, 11]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v2 : b2.all (validOddRow 30) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c2 : b2.map signature = [20000000000000002600000000006260, 20000000000000004360000000022276, 20000000000000005800000000046900, 20000000000000006760000000061156, 20000000000000006920000000073220, 20000000000000007720000000095860, 20000000000000008200000000110980, 20000000000000008360000000116276, 20000000000000008680000000119908, 20000000000000009640000000108820, 20000000000000010120000000180100, 20000000000000010920000000226868, 20000000000000011080000000227908, 20000000000000011560000000254116, 20000000000000011880000000181732, 20000000000000012520000000330148, 20000000000000012840000000154260, 20000000000000013480000000253012, 20000000000000013480000000402868, 20000000000000013800000000428900] := by cbv
theorem len2 : b2.length=20 := by rfl
def b3 : List (List ℕ) := [[1, 1, 1, 7, 7, 13], [1, 1, 3, 5, 5, 15], [1, 1, 3, 3, 9, 13], [1, 1, 3, 3, 11, 11], [1, 1, 1, 7, 9, 11], [1, 3, 3, 3, 5, 15], [1, 1, 1, 9, 9, 9], [1, 1, 3, 5, 7, 13], [3, 3, 3, 3, 3, 15], [1, 1, 5, 5, 5, 13], [1, 1, 3, 5, 9, 11], [1, 3, 3, 3, 7, 13], [1, 1, 3, 7, 7, 11], [1, 3, 3, 5, 5, 13], [1, 3, 3, 3, 9, 11], [1, 1, 3, 7, 9, 9], [1, 1, 5, 5, 7, 11], [3, 3, 3, 3, 5, 13], [1, 1, 5, 5, 9, 9], [1, 3, 3, 5, 7, 11]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v3 : b3.all (validOddRow 30) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c3 : b3.map signature = [20000000000000014120000000463460, 20000000000000014280000000276484, 20000000000000014440000000303460, 20000000000000014760000000321556, 20000000000000014920000000540100, 20000000000000015240000000225972, 20000000000000015400000000591220, 20000000000000015880000000362692, 20000000000000016200000000189540, 20000000000000016680000000361844, 20000000000000016680000000412708, 20000000000000016840000000291700, 20000000000000017320000000451540, 20000000000000017640000000299812, 20000000000000017640000000329940, 20000000000000017800000000484996, 20000000000000018120000000433028, 20000000000000018600000000249300, 20000000000000018600000000460084, 20000000000000019080000000361012] := by cbv
theorem len3 : b3.length=20 := by rfl
def b4 : List (List ℕ) := [[1, 1, 5, 7, 7, 9], [1, 3, 3, 5, 9, 9], [1, 3, 5, 5, 5, 11], [1, 1, 7, 7, 7, 7], [3, 3, 3, 3, 7, 11], [1, 3, 3, 7, 7, 9], [3, 3, 3, 3, 9, 9], [3, 3, 3, 5, 5, 11], [1, 3, 5, 5, 7, 9], [1, 3, 5, 7, 7, 7], [1, 5, 5, 5, 5, 9], [3, 3, 3, 5, 7, 9], [1, 5, 5, 5, 7, 7], [3, 3, 3, 7, 7, 7], [3, 3, 5, 5, 5, 9], [3, 3, 5, 5, 7, 7], [3, 5, 5, 5, 5, 7], [5, 5, 5, 5, 5, 5], [1, 1, 1, 1, 1, 1, 1, 23], [1, 1, 1, 1, 1, 1, 3, 21]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v4 : b4.all (validOddRow 30) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c4 : b4.map signature = [20000000000000019240000000482788, 20000000000000019560000000384228, 20000000000000019880000000353764, 20000000000000019880000000499604, 20000000000000020040000000298980, 20000000000000020200000000408724, 20000000000000020520000000317844, 20000000000000020840000000298132, 20000000000000021000000000392260, 20000000000000021640000000408052, 20000000000000021800000000378100, 20000000000000021960000000332532, 20000000000000022440000000391076, 20000000000000022600000000348580, 20000000000000022760000000323236, 20000000000000023400000000335956, 20000000000000024200000000324100, 20000000000000025000000000312500, 56000000000000005180000000011144, 56000000000000007580000000030584] := by cbv
theorem len4 : b4.length=20 := by rfl
def b5 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 5, 19], [1, 1, 1, 1, 1, 3, 3, 19], [1, 1, 1, 1, 1, 1, 7, 17], [1, 1, 1, 1, 1, 1, 9, 15], [1, 1, 1, 1, 1, 1, 11, 13], [1, 1, 1, 1, 1, 3, 5, 17], [1, 1, 1, 1, 3, 3, 3, 17], [1, 1, 1, 1, 1, 3, 7, 15], [1, 1, 1, 1, 1, 5, 5, 15], [1, 1, 1, 1, 1, 3, 9, 13], [1, 1, 1, 1, 1, 3, 11, 11], [1, 1, 1, 1, 3, 3, 5, 15], [1, 1, 1, 1, 1, 5, 7, 13], [1, 1, 1, 3, 3, 3, 3, 15], [1, 1, 1, 1, 1, 5, 9, 11], [1, 1, 1, 1, 3, 3, 7, 13], [1, 1, 1, 1, 1, 7, 7, 11], [1, 1, 1, 1, 3, 5, 5, 13], [1, 1, 1, 1, 3, 3, 9, 11], [1, 1, 1, 1, 1, 7, 9, 9]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v5 : b5.all (validOddRow 30) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c5 : b5.map signature = [56000000000000009500000000059960, 56000000000000010460000000065936, 56000000000000010940000000090056, 56000000000000011900000000113960, 56000000000000012380000000127064, 56000000000000012700000000118520, 56000000000000013660000000105040, 56000000000000014300000000169520, 56000000000000015100000000202760, 56000000000000015260000000205496, 56000000000000015580000000218384, 56000000000000016060000000163936, 56000000000000016700000000278120, 56000000000000017020000000138808, 56000000000000017500000000321560, 56000000000000017660000000217280, 56000000000000018140000000364016, 56000000000000018460000000232856, 56000000000000018460000000248176, 56000000000000018620000000396104] := by cbv
theorem len5 : b5.length=20 := by rfl
def b6 : List (List ℕ) := [[1, 1, 1, 3, 3, 3, 5, 13], [1, 1, 1, 1, 3, 5, 7, 11], [1, 1, 3, 3, 3, 3, 3, 13], [1, 1, 1, 1, 3, 5, 9, 9], [1, 1, 1, 1, 5, 5, 5, 11], [1, 1, 1, 3, 3, 3, 7, 11], [1, 1, 1, 1, 3, 7, 7, 9], [1, 1, 1, 3, 3, 3, 9, 9], [1, 1, 1, 3, 3, 5, 5, 11], [1, 1, 1, 1, 5, 5, 7, 9], [1, 1, 1, 1, 5, 7, 7, 7], [1, 1, 3, 3, 3, 3, 5, 11], [1, 1, 1, 3, 3, 5, 7, 9], [1, 1, 1, 3, 3, 7, 7, 7], [1, 3, 3, 3, 3, 3, 3, 11], [1, 1, 1, 3, 5, 5, 5, 9], [1, 1, 3, 3, 3, 3, 7, 9], [1, 1, 1, 3, 5, 5, 7, 7], [1, 1, 3, 3, 3, 5, 5, 9], [1, 1, 1, 5, 5, 5, 5, 7]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v6 : b6.all (validOddRow 30) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c6 : b6.map signature = [56000000000000019420000000191728, 56000000000000019900000000288800, 56000000000000020380000000161224, 56000000000000020380000000309880, 56000000000000020700000000287480, 56000000000000020860000000235000, 56000000000000021020000000336464, 56000000000000021340000000251344, 56000000000000021660000000239696, 56000000000000021820000000325160, 56000000000000022460000000342272, 56000000000000022620000000200488, 56000000000000022780000000272512, 56000000000000023420000000289496, 56000000000000023580000000169344, 56000000000000023580000000267608, 56000000000000023740000000227416, 56000000000000024220000000280880, 56000000000000024540000000226480, 56000000000000025020000000272648] := by cbv
theorem len6 : b6.length=20 := by rfl
def b7 : List (List ℕ) := [[1, 1, 3, 3, 3, 5, 7, 7], [1, 3, 3, 3, 3, 3, 5, 9], [1, 1, 3, 3, 5, 5, 5, 7], [1, 3, 3, 3, 3, 3, 7, 7], [3, 3, 3, 3, 3, 3, 3, 9], [1, 1, 3, 5, 5, 5, 5, 5], [1, 3, 3, 3, 3, 5, 5, 7], [1, 3, 3, 3, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 5, 7], [3, 3, 3, 3, 3, 5, 5, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 21], [1, 1, 1, 1, 1, 1, 1, 1, 3, 19], [1, 1, 1, 1, 1, 1, 1, 1, 5, 17], [1, 1, 1, 1, 1, 1, 1, 3, 3, 17], [1, 1, 1, 1, 1, 1, 1, 1, 7, 15], [1, 1, 1, 1, 1, 1, 1, 1, 9, 13], [1, 1, 1, 1, 1, 1, 1, 1, 11, 11], [1, 1, 1, 1, 1, 1, 1, 3, 5, 15], [1, 1, 1, 1, 1, 1, 3, 3, 3, 15], [1, 1, 1, 1, 1, 1, 1, 3, 7, 13]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v7 : b7.all (validOddRow 30) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c7 : b7.map signature = [56000000000000025180000000238600, 56000000000000025500000000191880, 56000000000000025980000000233312, 56000000000000026140000000202336, 56000000000000026460000000163296, 56000000000000026780000000227384, 56000000000000026940000000199480, 56000000000000027740000000195472, 56000000000000027900000000170640, 56000000000000028700000000168040, 120000000000000008400000000015960, 120000000000000011280000000036408, 120000000000000013520000000066648, 120000000000000014480000000066872, 120000000000000015120000000095928, 120000000000000016080000000116568, 120000000000000016400000000123960, 120000000000000016880000000111224, 120000000000000017840000000097112, 120000000000000018480000000151032] := by cbv
theorem len7 : b7.length=20 := by rfl
def b8 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 5, 5, 13], [1, 1, 1, 1, 1, 1, 1, 3, 9, 11], [1, 1, 1, 1, 1, 1, 3, 3, 5, 13], [1, 1, 1, 1, 1, 1, 1, 5, 7, 11], [1, 1, 1, 1, 1, 3, 3, 3, 3, 13], [1, 1, 1, 1, 1, 1, 1, 5, 9, 9], [1, 1, 1, 1, 1, 1, 3, 3, 7, 11], [1, 1, 1, 1, 1, 1, 1, 7, 7, 9], [1, 1, 1, 1, 1, 1, 3, 3, 9, 9], [1, 1, 1, 1, 1, 1, 3, 5, 5, 11], [1, 1, 1, 1, 1, 3, 3, 3, 5, 11], [1, 1, 1, 1, 1, 1, 3, 5, 7, 9], [1, 1, 1, 1, 1, 1, 3, 7, 7, 7], [1, 1, 1, 1, 3, 3, 3, 3, 3, 11], [1, 1, 1, 1, 1, 1, 5, 5, 5, 9], [1, 1, 1, 1, 1, 3, 3, 3, 7, 9], [1, 1, 1, 1, 1, 1, 5, 5, 7, 7], [1, 1, 1, 1, 1, 3, 3, 5, 5, 9], [1, 1, 1, 1, 1, 3, 3, 5, 7, 7], [1, 1, 1, 1, 3, 3, 3, 3, 5, 9]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v8 : b8.all (validOddRow 30) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c8 : b8.map signature = [120000000000000019280000000173784, 120000000000000019280000000174008, 120000000000000020240000000141752, 120000000000000020720000000223608, 120000000000000021200000000119960, 120000000000000021200000000242264, 120000000000000021680000000177752, 120000000000000021840000000270648, 120000000000000022160000000191288, 120000000000000022480000000187704, 120000000000000023440000000155672, 120000000000000023600000000218360, 120000000000000024240000000235992, 120000000000000024400000000131320, 120000000000000024400000000217560, 120000000000000024560000000179672, 120000000000000025040000000231096, 120000000000000025360000000182456, 120000000000000026000000000194456, 120000000000000026320000000153496] := by cbv
theorem len8 : b8.length=20 := by rfl
def b9 : List (List ℕ) := [[1, 1, 1, 1, 1, 3, 5, 5, 5, 7], [1, 1, 1, 1, 3, 3, 3, 3, 7, 7], [1, 1, 1, 3, 3, 3, 3, 3, 3, 9], [1, 1, 1, 1, 1, 5, 5, 5, 5, 5], [1, 1, 1, 1, 3, 3, 3, 5, 5, 7], [1, 1, 1, 1, 3, 3, 5, 5, 5, 5], [1, 1, 1, 3, 3, 3, 3, 3, 5, 7], [1, 1, 1, 3, 3, 3, 3, 5, 5, 5], [1, 1, 3, 3, 3, 3, 3, 3, 3, 7], [1, 1, 3, 3, 3, 3, 3, 3, 5, 5], [1, 3, 3, 3, 3, 3, 3, 3, 3, 5], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 19], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 17], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 15], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 15], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 7, 13], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 9, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 13], [1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 13]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v9 : b9.all (validOddRow 30) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c9 : b9.map signature = [120000000000000026800000000192120, 120000000000000026960000000163448, 120000000000000027280000000130168, 120000000000000027600000000188760, 120000000000000027760000000163160, 120000000000000028560000000161336, 120000000000000028720000000138808, 120000000000000029520000000138008, 120000000000000029680000000118552, 120000000000000030480000000118264, 120000000000000031440000000101592, 120000000000000032400000000087480, 220000000000000012100000000020020, 220000000000000015300000000039540, 220000000000000017700000000067620, 220000000000000018660000000064236, 220000000000000019300000000092740, 220000000000000020100000000107220, 220000000000000021060000000099156, 220000000000000022020000000085788] := by cbv
theorem len9 : b9.length=20 := by rfl
def b10 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 7, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 9, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 5, 11], [1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 5, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 7, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 7, 7, 7], [1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 11], [1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 7, 9], [1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 5, 9], [1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 7, 7], [1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 5, 9], [1, 1, 1, 1, 1, 1, 1, 1, 5, 5, 5, 7], [1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 7, 7], [1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 9], [1, 1, 1, 1, 1, 1, 1, 3, 3, 5, 5, 7], [1, 1, 1, 1, 1, 1, 1, 3, 5, 5, 5, 5], [1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 5, 7], [1, 1, 1, 1, 1, 1, 3, 3, 3, 5, 5, 5], [1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 7], [1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 5, 5]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v10 : b10.all (validOddRow 30) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c10 : b10.map signature = [220000000000000022500000000127020, 220000000000000022980000000137460, 220000000000000023300000000141940, 220000000000000024260000000116796, 220000000000000024420000000169860, 220000000000000025060000000187852, 220000000000000025220000000098948, 220000000000000025380000000137292, 220000000000000026180000000143508, 220000000000000026820000000155100, 220000000000000027140000000119900, 220000000000000027620000000155428, 220000000000000027780000000129060, 220000000000000028100000000101540, 220000000000000028580000000131052, 220000000000000029380000000131124, 220000000000000029540000000110900, 220000000000000030340000000111612, 220000000000000030500000000094460, 220000000000000031300000000095300] := by cbv
theorem len10 : b10.length=20 := by rfl
def b11 : List (List ℕ) := [[1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 5], [1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 17], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 15], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 13], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 13], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 7, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 9, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 7, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 5, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 7, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 5, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 7, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 5, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 5, 5, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 5, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 5, 5, 5]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v11 : b11.all (validOddRow 30) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c11 : b11.map signature = [220000000000000032260000000081676, 220000000000000033220000000070228, 364000000000000016120000000022828, 364000000000000019480000000039964, 364000000000000021880000000063724, 364000000000000022840000000058492, 364000000000000023320000000082588, 364000000000000023800000000089644, 364000000000000025080000000083644, 364000000000000026040000000072012, 364000000000000026200000000100060, 364000000000000027000000000109420, 364000000000000027640000000120316, 364000000000000027960000000090876, 364000000000000028600000000098956, 364000000000000028920000000077196, 364000000000000029400000000102940, 364000000000000030200000000104620, 364000000000000030360000000086700, 364000000000000031160000000088636] := by cbv
theorem len11 : b11.length=20 := by rfl
def b12 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 7], [1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 5, 5], [1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 5], [1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 15], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 13], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 7, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 7, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 5, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 5, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 5, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 5, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 13]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v12 : b12.all (validOddRow 30) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c12 : b12.map signature = [364000000000000031320000000073788, 364000000000000032120000000075468, 364000000000000033080000000064604, 364000000000000034040000000055532, 560000000000000020300000000024080, 560000000000000023660000000037856, 560000000000000025900000000056000, 560000000000000026860000000050296, 560000000000000027020000000067760, 560000000000000028780000000066208, 560000000000000029420000000072920, 560000000000000029740000000056920, 560000000000000030220000000078608, 560000000000000031180000000065992, 560000000000000031980000000068864, 560000000000000032140000000056320, 560000000000000032940000000058552, 560000000000000033900000000050160, 560000000000000034860000000043176, 816000000000000024480000000023664] := by cbv
theorem len12 : b12.length=20 := by rfl
def b13 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 7, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 9]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v13 : b13.all (validOddRow 30) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c13 : b13.map signature = [816000000000000027680000000033584, 816000000000000029600000000045680, 816000000000000030240000000050736, 816000000000000030560000000040496] := by cbv
theorem len13 : b13.length=4 := by rfl
def rows : List (List ℕ) := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem cert : lowerCheck 30 rows=true := by
  simp only [lowerCheck,Bool.and_eq_true,rows,List.all_append,List.map_append,v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,Bool.true_and]
  cbv
theorem rlen : rows.length=264 := by simp only [rows,List.length_append,len0,len1,len2,len3,len4,len5,len6,len7,len8,len9,len10,len11,len12,len13] <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s0 : (longSegment 30 0).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s1 : (longSegment 30 1).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s2 : (longSegment 30 2).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s3 : (longSegment 30 3).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s4 : (longSegment 30 4).length=108 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s5 : (longSegment 30 5).length=68 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s6 : (longSegment 30 6).length=14 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s7 : (longSegment 30 7).length=0 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s8 : (longSegment 30 8).length=0 := by rw [longSegment_empty 30 8 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s9 : (longSegment 30 9).length=0 := by rw [longSegment_empty 30 9 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s10 : (longSegment 30 10).length=0 := by rw [longSegment_empty 30 10 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s11 : (longSegment 30 11).length=0 := by rw [longSegment_empty 30 11 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s12 : (longSegment 30 12).length=0 := by rw [longSegment_empty 30 12 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s13 : (longSegment 30 13).length=0 := by rw [longSegment_empty 30 13 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s14 : (longSegment 30 14).length=0 := by rw [longSegment_empty 30 14 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s15 : (longSegment 30 15).length=0 := by rw [longSegment_empty 30 15 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s16 : (longSegment 30 16).length=0 := by rw [longSegment_empty 30 16 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s17 : (longSegment 30 17).length=0 := by rw [longSegment_empty 30 17 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s18 : (longSegment 30 18).length=0 := by rw [longSegment_empty 30 18 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s19 : (longSegment 30 19).length=0 := by rw [longSegment_empty 30 19 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s20 : (longSegment 30 20).length=0 := by rw [longSegment_empty 30 20 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s21 : (longSegment 30 21).length=0 := by rw [longSegment_empty 30 21 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s22 : (longSegment 30 22).length=0 := by rw [longSegment_empty 30 22 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s23 : (longSegment 30 23).length=0 := by rw [longSegment_empty 30 23 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s24 : (longSegment 30 24).length=0 := by rw [longSegment_empty 30 24 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s25 : (longSegment 30 25).length=0 := by rw [longSegment_empty 30 25 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s26 : (longSegment 30 26).length=0 := by rw [longSegment_empty 30 26 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s27 : (longSegment 30 27).length=0 := by rw [longSegment_empty 30 27 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s28 : (longSegment 30 28).length=0 := by rw [longSegment_empty 30 28 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s29 : (longSegment 30 29).length=0 := by rw [longSegment_empty 30 29 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s30 : (longSegment 30 30).length=0 := by rw [longSegment_empty 30 30 (by decide)]; rfl
theorem q0 : ((List.range 0).flatMap (longSegment 30)).length=0 := rfl
theorem q1 : ((List.range 1).flatMap (longSegment 30)).length=0 := by
  change ((List.range (0+1)).flatMap (longSegment 30)).length=_
  rw [range_count_succ,q0,s0]
theorem q2 : ((List.range 2).flatMap (longSegment 30)).length=0 := by
  change ((List.range (1+1)).flatMap (longSegment 30)).length=_
  rw [range_count_succ,q1,s1]
theorem q3 : ((List.range 3).flatMap (longSegment 30)).length=0 := by
  change ((List.range (2+1)).flatMap (longSegment 30)).length=_
  rw [range_count_succ,q2,s2]
theorem q4 : ((List.range 4).flatMap (longSegment 30)).length=0 := by
  change ((List.range (3+1)).flatMap (longSegment 30)).length=_
  rw [range_count_succ,q3,s3]
theorem q5 : ((List.range 5).flatMap (longSegment 30)).length=108 := by
  change ((List.range (4+1)).flatMap (longSegment 30)).length=_
  rw [range_count_succ,q4,s4]
theorem q6 : ((List.range 6).flatMap (longSegment 30)).length=176 := by
  change ((List.range (5+1)).flatMap (longSegment 30)).length=_
  rw [range_count_succ,q5,s5]
theorem q7 : ((List.range 7).flatMap (longSegment 30)).length=190 := by
  change ((List.range (6+1)).flatMap (longSegment 30)).length=_
  rw [range_count_succ,q6,s6]
theorem q8 : ((List.range 8).flatMap (longSegment 30)).length=190 := by
  change ((List.range (7+1)).flatMap (longSegment 30)).length=_
  rw [range_count_succ,q7,s7]
theorem q9 : ((List.range 9).flatMap (longSegment 30)).length=190 := by
  change ((List.range (8+1)).flatMap (longSegment 30)).length=_
  rw [range_count_succ,q8,s8]
theorem q10 : ((List.range 10).flatMap (longSegment 30)).length=190 := by
  change ((List.range (9+1)).flatMap (longSegment 30)).length=_
  rw [range_count_succ,q9,s9]
theorem q11 : ((List.range 11).flatMap (longSegment 30)).length=190 := by
  change ((List.range (10+1)).flatMap (longSegment 30)).length=_
  rw [range_count_succ,q10,s10]
theorem q12 : ((List.range 12).flatMap (longSegment 30)).length=190 := by
  change ((List.range (11+1)).flatMap (longSegment 30)).length=_
  rw [range_count_succ,q11,s11]
theorem q13 : ((List.range 13).flatMap (longSegment 30)).length=190 := by
  change ((List.range (12+1)).flatMap (longSegment 30)).length=_
  rw [range_count_succ,q12,s12]
theorem q14 : ((List.range 14).flatMap (longSegment 30)).length=190 := by
  change ((List.range (13+1)).flatMap (longSegment 30)).length=_
  rw [range_count_succ,q13,s13]
theorem q15 : ((List.range 15).flatMap (longSegment 30)).length=190 := by
  change ((List.range (14+1)).flatMap (longSegment 30)).length=_
  rw [range_count_succ,q14,s14]
theorem q16 : ((List.range 16).flatMap (longSegment 30)).length=190 := by
  change ((List.range (15+1)).flatMap (longSegment 30)).length=_
  rw [range_count_succ,q15,s15]
theorem q17 : ((List.range 17).flatMap (longSegment 30)).length=190 := by
  change ((List.range (16+1)).flatMap (longSegment 30)).length=_
  rw [range_count_succ,q16,s16]
theorem q18 : ((List.range 18).flatMap (longSegment 30)).length=190 := by
  change ((List.range (17+1)).flatMap (longSegment 30)).length=_
  rw [range_count_succ,q17,s17]
theorem q19 : ((List.range 19).flatMap (longSegment 30)).length=190 := by
  change ((List.range (18+1)).flatMap (longSegment 30)).length=_
  rw [range_count_succ,q18,s18]
theorem q20 : ((List.range 20).flatMap (longSegment 30)).length=190 := by
  change ((List.range (19+1)).flatMap (longSegment 30)).length=_
  rw [range_count_succ,q19,s19]
theorem q21 : ((List.range 21).flatMap (longSegment 30)).length=190 := by
  change ((List.range (20+1)).flatMap (longSegment 30)).length=_
  rw [range_count_succ,q20,s20]
theorem q22 : ((List.range 22).flatMap (longSegment 30)).length=190 := by
  change ((List.range (21+1)).flatMap (longSegment 30)).length=_
  rw [range_count_succ,q21,s21]
theorem q23 : ((List.range 23).flatMap (longSegment 30)).length=190 := by
  change ((List.range (22+1)).flatMap (longSegment 30)).length=_
  rw [range_count_succ,q22,s22]
theorem q24 : ((List.range 24).flatMap (longSegment 30)).length=190 := by
  change ((List.range (23+1)).flatMap (longSegment 30)).length=_
  rw [range_count_succ,q23,s23]
theorem q25 : ((List.range 25).flatMap (longSegment 30)).length=190 := by
  change ((List.range (24+1)).flatMap (longSegment 30)).length=_
  rw [range_count_succ,q24,s24]
theorem q26 : ((List.range 26).flatMap (longSegment 30)).length=190 := by
  change ((List.range (25+1)).flatMap (longSegment 30)).length=_
  rw [range_count_succ,q25,s25]
theorem q27 : ((List.range 27).flatMap (longSegment 30)).length=190 := by
  change ((List.range (26+1)).flatMap (longSegment 30)).length=_
  rw [range_count_succ,q26,s26]
theorem q28 : ((List.range 28).flatMap (longSegment 30)).length=190 := by
  change ((List.range (27+1)).flatMap (longSegment 30)).length=_
  rw [range_count_succ,q27,s27]
theorem q29 : ((List.range 29).flatMap (longSegment 30)).length=190 := by
  change ((List.range (28+1)).flatMap (longSegment 30)).length=_
  rw [range_count_succ,q28,s28]
theorem q30 : ((List.range 30).flatMap (longSegment 30)).length=190 := by
  change ((List.range (29+1)).flatMap (longSegment 30)).length=_
  rw [range_count_succ,q29,s29]
theorem q31 : ((List.range 31).flatMap (longSegment 30)).length=190 := by
  change ((List.range (30+1)).flatMap (longSegment 30)).length=_
  rw [range_count_succ,q30,s30]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem single : (singletonProducts 30).length=73 := by
  unfold singletonProducts codes
  rw [show (tuples (fun _ => True) 0 3 30 1).map List.prod = [28, 54, 78, 100, 120, 138, 154, 168, 180, 190, 198, 204, 208, 210, 104, 150, 192, 230, 264, 294, 320, 342, 360, 374, 384, 390, 392, 216, 276, 330, 378, 420, 456, 486, 510, 528, 540, 546, 352, 420, 480, 532, 576, 612, 640, 660, 672, 676, 500, 570, 630, 680, 720, 750, 770, 780, 648, 714, 768, 810, 840, 858, 864, 784, 840, 882, 910, 924, 896, 936, 960, 968, 972, 990, 1000] from by cbv]
  have hsort : ([28, 54, 78, 100, 120, 138, 154, 168, 180, 190, 198, 204, 208, 210, 104, 150, 192, 230, 264, 294, 320, 342, 360, 374, 384, 390, 392, 216, 276, 330, 378, 420, 456, 486, 510, 528, 540, 546, 352, 420, 480, 532, 576, 612, 640, 660, 672, 676, 500, 570, 630, 680, 720, 750, 770, 780, 648, 714, 768, 810, 840, 858, 864, 784, 840, 882, 910, 924, 896, 936, 960, 968, 972, 990, 1000] : List ℕ).mergeSort (·≤·) = [28, 54, 78, 100, 104, 120, 138, 150, 154, 168, 180, 190, 192, 198, 204, 208, 210, 216, 230, 264, 276, 294, 320, 330, 342, 352, 360, 374, 378, 384, 390, 392, 420, 420, 456, 480, 486, 500, 510, 528, 532, 540, 546, 570, 576, 612, 630, 640, 648, 660, 672, 676, 680, 714, 720, 750, 768, 770, 780, 784, 810, 840, 840, 858, 864, 882, 896, 910, 924, 936, 960, 968, 972, 990, 1000] := by
    apply List.Perm.eq_of_pairwise (fun a b _ _ h1 h2=>Nat.le_antisymm h1 h2)
    · exact List.sortedLE_mergeSort.pairwise
    · decide
    · exact (List.mergeSort_perm _ _).trans (by decide)
  rw [hsort]
  cbv
theorem up : 1+(longStrict 30).length+(singletonProducts 30).length≤rows.length := by rw [longStrict_length,q31,single,rlen]
theorem result : Arxiv.«2408.13346».distinctCount 3 30 ≤ Arxiv.«2408.13346».oddCount 3 30 := fastSmall_sound 30 rows cert up
#print axioms result
end Block30
