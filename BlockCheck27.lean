module

public import BlockTools

/-! # BlockCheck27: proof of Ballantine–Beck–Merca Conjecture 1(ii). -/

@[expose] public section
open TripleFinite
namespace Block27
def b0 : List (List ℕ) := [[27], [1, 1, 25], [1, 3, 23], [1, 5, 21], [1, 7, 19], [1, 9, 17], [1, 11, 15], [1, 13, 13], [3, 3, 21], [3, 5, 19], [3, 7, 17], [3, 9, 15], [5, 5, 17], [3, 11, 13], [5, 7, 15], [5, 9, 13], [5, 11, 11], [7, 7, 13], [7, 9, 11], [9, 9, 9]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v0 : b0.all (validOddRow 27) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c0 : b0.map signature = [0, 1000000000000000250000000000625, 1000000000000000690000000004761, 1000000000000001050000000011025, 1000000000000001330000000017689, 1000000000000001530000000023409, 1000000000000001650000000027225, 1000000000000001690000000028561, 1000000000000001890000000035721, 1000000000000002850000000081225, 1000000000000003570000000127449, 1000000000000004050000000164025, 1000000000000004250000000180625, 1000000000000004290000000184041, 1000000000000005250000000275625, 1000000000000005850000000342225, 1000000000000006050000000366025, 1000000000000006370000000405769, 1000000000000006930000000480249, 1000000000000007290000000531441] := by cbv
theorem len0 : b0.length=20 := by rfl
def b1 : List (List ℕ) := [[1, 1, 1, 1, 23], [1, 1, 1, 3, 21], [1, 1, 1, 5, 19], [1, 1, 1, 7, 17], [1, 1, 3, 3, 19], [1, 1, 1, 9, 15], [1, 1, 1, 11, 13], [1, 1, 3, 5, 17], [1, 3, 3, 3, 17], [1, 1, 3, 7, 15], [1, 1, 3, 9, 13], [1, 1, 5, 5, 15], [1, 1, 3, 11, 11], [1, 3, 3, 5, 15], [1, 1, 5, 7, 13], [3, 3, 3, 3, 15], [1, 1, 5, 9, 11], [1, 3, 3, 7, 13], [1, 1, 7, 7, 11], [1, 3, 3, 9, 11]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v1 : b1.all (validOddRow 27) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c1 : b1.map signature = [10000000000000001420000000003178, 10000000000000002620000000013258, 10000000000000003580000000028234, 10000000000000004300000000043498, 10000000000000004420000000042778, 10000000000000004780000000055594, 10000000000000005020000000062218, 10000000000000005820000000085450, 10000000000000006660000000079002, 10000000000000006820000000126490, 10000000000000007420000000155338, 10000000000000007500000000164650, 10000000000000007620000000165658, 10000000000000008340000000131706, 10000000000000008620000000234730, 10000000000000009180000000112266, 10000000000000009180000000274954, 10000000000000009460000000179002, 10000000000000009700000000319258, 10000000000000010020000000206298] := by cbv
theorem len1 : b1.length=20 := by rfl
def b2 : List (List ℕ) := [[1, 1, 7, 9, 9], [1, 3, 5, 5, 13], [3, 3, 3, 5, 13], [1, 3, 5, 7, 11], [1, 3, 5, 9, 9], [1, 5, 5, 5, 11], [3, 3, 3, 7, 11], [1, 3, 7, 7, 9], [3, 3, 3, 9, 9], [3, 3, 5, 5, 11], [1, 5, 5, 7, 9], [1, 5, 7, 7, 7], [3, 3, 5, 7, 9], [3, 3, 7, 7, 7], [3, 5, 5, 5, 9], [3, 5, 5, 7, 7], [5, 5, 5, 5, 7], [1, 1, 1, 1, 1, 1, 21], [1, 1, 1, 1, 1, 3, 19], [1, 1, 1, 1, 1, 5, 17]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v2 : b2.all (validOddRow 27) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c2 : b2.map signature = [10000000000000010060000000350698, 10000000000000010140000000198346, 10000000000000010980000000161946, 10000000000000011220000000251770, 10000000000000011580000000271818, 10000000000000011900000000253450, 10000000000000012060000000202122, 10000000000000012100000000299482, 10000000000000012420000000217242, 10000000000000012740000000209626, 10000000000000012780000000290794, 10000000000000013300000000308602, 10000000000000013620000000241722, 10000000000000014140000000259210, 10000000000000014300000000239050, 10000000000000014820000000252634, 10000000000000015500000000246250, 35000000000000003350000000006635, 35000000000000005150000000019955, 35000000000000006550000000039275] := by cbv
theorem len2 : b2.length=20 := by rfl
def b3 : List (List ℕ) := [[1, 1, 1, 1, 3, 3, 17], [1, 1, 1, 1, 1, 7, 15], [1, 1, 1, 1, 1, 9, 13], [1, 1, 1, 1, 1, 11, 11], [1, 1, 1, 1, 3, 5, 15], [1, 1, 1, 3, 3, 3, 15], [1, 1, 1, 1, 3, 7, 13], [1, 1, 1, 1, 3, 9, 11], [1, 1, 1, 1, 5, 5, 13], [1, 1, 1, 3, 3, 5, 13], [1, 1, 1, 1, 5, 7, 11], [1, 1, 1, 1, 5, 9, 9], [1, 1, 3, 3, 3, 3, 13], [1, 1, 1, 3, 3, 7, 11], [1, 1, 1, 1, 7, 7, 9], [1, 1, 1, 3, 3, 9, 9], [1, 1, 1, 3, 5, 5, 11], [1, 1, 3, 3, 3, 5, 11], [1, 1, 1, 3, 5, 7, 9], [1, 1, 1, 3, 7, 7, 7]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v3 : b3.all (validOddRow 27) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c3 : b3.map signature = [35000000000000007390000000046387, 35000000000000007550000000057875, 35000000000000008150000000070955, 35000000000000008350000000075635, 35000000000000009070000000083683, 35000000000000009910000000075115, 35000000000000010190000000116867, 35000000000000010750000000135955, 35000000000000010870000000143243, 35000000000000011710000000115795, 35000000000000011950000000190115, 35000000000000012310000000207595, 35000000000000012550000000098395, 35000000000000012790000000148267, 35000000000000012830000000236915, 35000000000000013150000000160435, 35000000000000013470000000160883, 35000000000000014310000000132475, 35000000000000014350000000190531, 35000000000000014870000000208523] := by cbv
theorem len3 : b3.length=20 := by rfl
def b4 : List (List ℕ) := [[1, 1, 1, 5, 5, 5, 9], [1, 3, 3, 3, 3, 3, 11], [1, 1, 3, 3, 3, 7, 9], [1, 1, 1, 5, 5, 7, 7], [1, 1, 3, 3, 5, 5, 9], [1, 1, 3, 3, 5, 7, 7], [1, 3, 3, 3, 3, 5, 9], [1, 1, 3, 5, 5, 5, 7], [1, 3, 3, 3, 3, 7, 7], [3, 3, 3, 3, 3, 3, 9], [1, 1, 5, 5, 5, 5, 5], [1, 3, 3, 3, 5, 5, 7], [1, 3, 3, 5, 5, 5, 5], [3, 3, 3, 3, 3, 5, 7], [3, 3, 3, 3, 5, 5, 5], [1, 1, 1, 1, 1, 1, 1, 1, 19], [1, 1, 1, 1, 1, 1, 1, 3, 17], [1, 1, 1, 1, 1, 1, 1, 5, 15], [1, 1, 1, 1, 1, 1, 3, 3, 15], [1, 1, 1, 1, 1, 1, 1, 7, 13]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v4 : b4.all (validOddRow 27) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c4 : b4.map signature = [35000000000000015030000000191819, 35000000000000015150000000111555, 35000000000000015190000000155083, 35000000000000015550000000205523, 35000000000000015870000000159763, 35000000000000016390000000171739, 35000000000000016710000000133659, 35000000000000017070000000170915, 35000000000000017230000000143395, 35000000000000017550000000112995, 35000000000000017750000000168875, 35000000000000017910000000144427, 35000000000000018590000000143731, 35000000000000018750000000122355, 35000000000000019430000000122491, 84000000000000005880000000010164, 84000000000000008120000000024500, 84000000000000009800000000044660, 84000000000000010640000000046676, 84000000000000010920000000062580] := by cbv
theorem len4 : b4.length=20 := by rfl
def b5 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 9, 11], [1, 1, 1, 1, 1, 1, 3, 5, 13], [1, 1, 1, 1, 1, 3, 3, 3, 13], [1, 1, 1, 1, 1, 1, 3, 7, 11], [1, 1, 1, 1, 1, 1, 3, 9, 9], [1, 1, 1, 1, 1, 1, 5, 5, 11], [1, 1, 1, 1, 1, 3, 3, 5, 11], [1, 1, 1, 1, 1, 1, 5, 7, 9], [1, 1, 1, 1, 1, 1, 7, 7, 7], [1, 1, 1, 1, 3, 3, 3, 3, 11], [1, 1, 1, 1, 1, 3, 3, 7, 9], [1, 1, 1, 1, 1, 3, 5, 5, 9], [1, 1, 1, 1, 1, 3, 5, 7, 7], [1, 1, 1, 1, 3, 3, 3, 5, 9], [1, 1, 1, 1, 1, 5, 5, 5, 7], [1, 1, 1, 1, 3, 3, 3, 7, 7], [1, 1, 1, 3, 3, 3, 3, 3, 9], [1, 1, 1, 1, 3, 3, 5, 5, 7], [1, 1, 1, 1, 3, 5, 5, 5, 5], [1, 1, 1, 3, 3, 3, 3, 5, 7]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v5 : b5.all (validOddRow 27) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c5 : b5.map signature = [84000000000000011480000000072884, 84000000000000012440000000076916, 84000000000000013280000000067796, 84000000000000013520000000100820, 84000000000000013880000000109748, 84000000000000014200000000118260, 84000000000000015040000000096596, 84000000000000015080000000144884, 84000000000000015600000000163092, 84000000000000015880000000082036, 84000000000000015920000000115412, 84000000000000016600000000123380, 84000000000000017120000000134804, 84000000000000017440000000102484, 84000000000000017800000000136500, 84000000000000017960000000111284, 84000000000000018280000000086644, 84000000000000018640000000114452, 84000000000000019320000000115508, 84000000000000019480000000096436] := by cbv
theorem len5 : b5.length=20 := by rfl
def b6 : List (List ℕ) := [[1, 1, 1, 3, 3, 3, 5, 5, 5], [1, 1, 3, 3, 3, 3, 3, 3, 7], [1, 1, 3, 3, 3, 3, 3, 5, 5], [1, 3, 3, 3, 3, 3, 3, 3, 5], [3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 17], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 15], [1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 13], [1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 13], [1, 1, 1, 1, 1, 1, 1, 1, 1, 7, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 9, 9], [1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 11], [1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 11], [1, 1, 1, 1, 1, 1, 1, 1, 3, 7, 9], [1, 1, 1, 1, 1, 1, 1, 1, 5, 5, 9], [1, 1, 1, 1, 1, 1, 1, 1, 5, 7, 7], [1, 1, 1, 1, 1, 1, 1, 3, 3, 5, 9], [1, 1, 1, 1, 1, 1, 1, 3, 3, 7, 7], [1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 9], [1, 1, 1, 1, 1, 1, 1, 3, 5, 5, 7]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v6 : b6.all (validOddRow 27) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c6 : b6.map signature = [84000000000000020160000000097940, 84000000000000020320000000081940, 84000000000000021000000000083380, 84000000000000021840000000071316, 84000000000000022680000000061236, 165000000000000008850000000013125, 165000000000000011370000000026733, 165000000000000013170000000045093, 165000000000000014010000000043965, 165000000000000014250000000059565, 165000000000000014610000000064965, 165000000000000015770000000066333, 165000000000000016610000000057845, 165000000000000016650000000080781, 165000000000000017330000000091749, 165000000000000017850000000102333, 165000000000000018170000000075773, 165000000000000018690000000083349, 165000000000000019010000000064469, 165000000000000019370000000088365] := by cbv
theorem len6 : b6.length=20 := by rfl
def b7 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 5, 5, 5, 5], [1, 1, 1, 1, 1, 1, 3, 3, 3, 5, 7], [1, 1, 1, 1, 1, 1, 3, 3, 5, 5, 5], [1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 7], [1, 1, 1, 1, 1, 3, 3, 3, 3, 5, 5], [1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 5], [1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 15], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 13], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 7, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 7, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 5, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 5, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 5, 5], [1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 7], [1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 5, 5]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v7 : b7.all (validOddRow 27) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c7 : b7.map signature = [165000000000000020050000000090885, 165000000000000020210000000074117, 165000000000000020890000000076701, 165000000000000021050000000063005, 165000000000000021730000000065141, 165000000000000022570000000055693, 165000000000000023410000000047845, 286000000000000012100000000015070, 286000000000000014740000000026686, 286000000000000016500000000041470, 286000000000000017340000000038766, 286000000000000017380000000050974, 286000000000000018900000000053310, 286000000000000019420000000059374, 286000000000000019740000000046254, 286000000000000020100000000065950, 286000000000000020940000000055182, 286000000000000021620000000058558, 286000000000000021780000000047166, 286000000000000022460000000049710] := by cbv
theorem len7 : b7.length=20 := by rfl
def b8 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 5], [1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 13], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 7, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 5, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 5, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 11]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v8 : b8.all (validOddRow 27) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c8 : b8.map signature = [286000000000000023300000000042590, 286000000000000024140000000036686, 455000000000000015470000000015743, 455000000000000018070000000024583, 455000000000000019630000000034879, 455000000000000020150000000039143, 455000000000000020470000000031783, 455000000000000021670000000039415, 455000000000000022350000000043295, 455000000000000022510000000034207, 455000000000000023190000000036871, 455000000000000024030000000031791, 455000000000000024870000000027543, 680000000000000018800000000015080] := by cbv
theorem len8 : b8.length=14 := by rfl
def rows : List (List ℕ) := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem cert : lowerCheck 27 rows=true := by
  simp only [lowerCheck,Bool.and_eq_true,rows,List.all_append,List.map_append,v0,v1,v2,v3,v4,v5,v6,v7,v8,c0,c1,c2,c3,c4,c5,c6,c7,c8,Bool.true_and]
  cbv
theorem rlen : rows.length=174 := by simp only [rows,List.length_append,len0,len1,len2,len3,len4,len5,len6,len7,len8] <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s0 : (longSegment 27 0).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s1 : (longSegment 27 1).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s2 : (longSegment 27 2).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s3 : (longSegment 27 3).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s4 : (longSegment 27 4).length=72 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s5 : (longSegment 27 5).length=39 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s6 : (longSegment 27 6).length=3 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s7 : (longSegment 27 7).length=0 := by rw [longSegment_empty 27 7 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s8 : (longSegment 27 8).length=0 := by rw [longSegment_empty 27 8 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s9 : (longSegment 27 9).length=0 := by rw [longSegment_empty 27 9 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s10 : (longSegment 27 10).length=0 := by rw [longSegment_empty 27 10 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s11 : (longSegment 27 11).length=0 := by rw [longSegment_empty 27 11 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s12 : (longSegment 27 12).length=0 := by rw [longSegment_empty 27 12 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s13 : (longSegment 27 13).length=0 := by rw [longSegment_empty 27 13 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s14 : (longSegment 27 14).length=0 := by rw [longSegment_empty 27 14 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s15 : (longSegment 27 15).length=0 := by rw [longSegment_empty 27 15 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s16 : (longSegment 27 16).length=0 := by rw [longSegment_empty 27 16 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s17 : (longSegment 27 17).length=0 := by rw [longSegment_empty 27 17 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s18 : (longSegment 27 18).length=0 := by rw [longSegment_empty 27 18 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s19 : (longSegment 27 19).length=0 := by rw [longSegment_empty 27 19 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s20 : (longSegment 27 20).length=0 := by rw [longSegment_empty 27 20 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s21 : (longSegment 27 21).length=0 := by rw [longSegment_empty 27 21 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s22 : (longSegment 27 22).length=0 := by rw [longSegment_empty 27 22 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s23 : (longSegment 27 23).length=0 := by rw [longSegment_empty 27 23 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s24 : (longSegment 27 24).length=0 := by rw [longSegment_empty 27 24 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s25 : (longSegment 27 25).length=0 := by rw [longSegment_empty 27 25 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s26 : (longSegment 27 26).length=0 := by rw [longSegment_empty 27 26 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s27 : (longSegment 27 27).length=0 := by rw [longSegment_empty 27 27 (by decide)]; rfl
theorem q0 : ((List.range 0).flatMap (longSegment 27)).length=0 := rfl
theorem q1 : ((List.range 1).flatMap (longSegment 27)).length=0 := by
  change ((List.range (0+1)).flatMap (longSegment 27)).length=_
  rw [range_count_succ,q0,s0]
theorem q2 : ((List.range 2).flatMap (longSegment 27)).length=0 := by
  change ((List.range (1+1)).flatMap (longSegment 27)).length=_
  rw [range_count_succ,q1,s1]
theorem q3 : ((List.range 3).flatMap (longSegment 27)).length=0 := by
  change ((List.range (2+1)).flatMap (longSegment 27)).length=_
  rw [range_count_succ,q2,s2]
theorem q4 : ((List.range 4).flatMap (longSegment 27)).length=0 := by
  change ((List.range (3+1)).flatMap (longSegment 27)).length=_
  rw [range_count_succ,q3,s3]
theorem q5 : ((List.range 5).flatMap (longSegment 27)).length=72 := by
  change ((List.range (4+1)).flatMap (longSegment 27)).length=_
  rw [range_count_succ,q4,s4]
theorem q6 : ((List.range 6).flatMap (longSegment 27)).length=111 := by
  change ((List.range (5+1)).flatMap (longSegment 27)).length=_
  rw [range_count_succ,q5,s5]
theorem q7 : ((List.range 7).flatMap (longSegment 27)).length=114 := by
  change ((List.range (6+1)).flatMap (longSegment 27)).length=_
  rw [range_count_succ,q6,s6]
theorem q8 : ((List.range 8).flatMap (longSegment 27)).length=114 := by
  change ((List.range (7+1)).flatMap (longSegment 27)).length=_
  rw [range_count_succ,q7,s7]
theorem q9 : ((List.range 9).flatMap (longSegment 27)).length=114 := by
  change ((List.range (8+1)).flatMap (longSegment 27)).length=_
  rw [range_count_succ,q8,s8]
theorem q10 : ((List.range 10).flatMap (longSegment 27)).length=114 := by
  change ((List.range (9+1)).flatMap (longSegment 27)).length=_
  rw [range_count_succ,q9,s9]
theorem q11 : ((List.range 11).flatMap (longSegment 27)).length=114 := by
  change ((List.range (10+1)).flatMap (longSegment 27)).length=_
  rw [range_count_succ,q10,s10]
theorem q12 : ((List.range 12).flatMap (longSegment 27)).length=114 := by
  change ((List.range (11+1)).flatMap (longSegment 27)).length=_
  rw [range_count_succ,q11,s11]
theorem q13 : ((List.range 13).flatMap (longSegment 27)).length=114 := by
  change ((List.range (12+1)).flatMap (longSegment 27)).length=_
  rw [range_count_succ,q12,s12]
theorem q14 : ((List.range 14).flatMap (longSegment 27)).length=114 := by
  change ((List.range (13+1)).flatMap (longSegment 27)).length=_
  rw [range_count_succ,q13,s13]
theorem q15 : ((List.range 15).flatMap (longSegment 27)).length=114 := by
  change ((List.range (14+1)).flatMap (longSegment 27)).length=_
  rw [range_count_succ,q14,s14]
theorem q16 : ((List.range 16).flatMap (longSegment 27)).length=114 := by
  change ((List.range (15+1)).flatMap (longSegment 27)).length=_
  rw [range_count_succ,q15,s15]
theorem q17 : ((List.range 17).flatMap (longSegment 27)).length=114 := by
  change ((List.range (16+1)).flatMap (longSegment 27)).length=_
  rw [range_count_succ,q16,s16]
theorem q18 : ((List.range 18).flatMap (longSegment 27)).length=114 := by
  change ((List.range (17+1)).flatMap (longSegment 27)).length=_
  rw [range_count_succ,q17,s17]
theorem q19 : ((List.range 19).flatMap (longSegment 27)).length=114 := by
  change ((List.range (18+1)).flatMap (longSegment 27)).length=_
  rw [range_count_succ,q18,s18]
theorem q20 : ((List.range 20).flatMap (longSegment 27)).length=114 := by
  change ((List.range (19+1)).flatMap (longSegment 27)).length=_
  rw [range_count_succ,q19,s19]
theorem q21 : ((List.range 21).flatMap (longSegment 27)).length=114 := by
  change ((List.range (20+1)).flatMap (longSegment 27)).length=_
  rw [range_count_succ,q20,s20]
theorem q22 : ((List.range 22).flatMap (longSegment 27)).length=114 := by
  change ((List.range (21+1)).flatMap (longSegment 27)).length=_
  rw [range_count_succ,q21,s21]
theorem q23 : ((List.range 23).flatMap (longSegment 27)).length=114 := by
  change ((List.range (22+1)).flatMap (longSegment 27)).length=_
  rw [range_count_succ,q22,s22]
theorem q24 : ((List.range 24).flatMap (longSegment 27)).length=114 := by
  change ((List.range (23+1)).flatMap (longSegment 27)).length=_
  rw [range_count_succ,q23,s23]
theorem q25 : ((List.range 25).flatMap (longSegment 27)).length=114 := by
  change ((List.range (24+1)).flatMap (longSegment 27)).length=_
  rw [range_count_succ,q24,s24]
theorem q26 : ((List.range 26).flatMap (longSegment 27)).length=114 := by
  change ((List.range (25+1)).flatMap (longSegment 27)).length=_
  rw [range_count_succ,q25,s25]
theorem q27 : ((List.range 27).flatMap (longSegment 27)).length=114 := by
  change ((List.range (26+1)).flatMap (longSegment 27)).length=_
  rw [range_count_succ,q26,s26]
theorem q28 : ((List.range 28).flatMap (longSegment 27)).length=114 := by
  change ((List.range (27+1)).flatMap (longSegment 27)).length=_
  rw [range_count_succ,q27,s27]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem single : (singletonProducts 27).length=59 := by
  unfold singletonProducts codes
  rw [show (tuples (fun _ => True) 0 3 27 1).map List.prod = [25, 48, 69, 88, 105, 120, 133, 144, 153, 160, 165, 168, 169, 92, 132, 168, 200, 228, 252, 272, 288, 300, 308, 312, 189, 240, 285, 324, 357, 384, 405, 420, 429, 432, 304, 360, 408, 448, 480, 504, 520, 528, 425, 480, 525, 560, 585, 600, 605, 540, 588, 624, 648, 660, 637, 672, 693, 700, 704, 720, 729] from by cbv]
  have hsort : ([25, 48, 69, 88, 105, 120, 133, 144, 153, 160, 165, 168, 169, 92, 132, 168, 200, 228, 252, 272, 288, 300, 308, 312, 189, 240, 285, 324, 357, 384, 405, 420, 429, 432, 304, 360, 408, 448, 480, 504, 520, 528, 425, 480, 525, 560, 585, 600, 605, 540, 588, 624, 648, 660, 637, 672, 693, 700, 704, 720, 729] : List ℕ).mergeSort (·≤·) = [25, 48, 69, 88, 92, 105, 120, 132, 133, 144, 153, 160, 165, 168, 168, 169, 189, 200, 228, 240, 252, 272, 285, 288, 300, 304, 308, 312, 324, 357, 360, 384, 405, 408, 420, 425, 429, 432, 448, 480, 480, 504, 520, 525, 528, 540, 560, 585, 588, 600, 605, 624, 637, 648, 660, 672, 693, 700, 704, 720, 729] := by
    apply List.Perm.eq_of_pairwise (fun a b _ _ h1 h2=>Nat.le_antisymm h1 h2)
    · exact List.sortedLE_mergeSort.pairwise
    · decide
    · exact (List.mergeSort_perm _ _).trans (by decide)
  rw [hsort]
  cbv
theorem up : 1+(longStrict 27).length+(singletonProducts 27).length≤rows.length := by rw [longStrict_length,q28,single,rlen]
theorem result : Arxiv.«2408.13346».distinctCount 3 27 ≤ Arxiv.«2408.13346».oddCount 3 27 := fastSmall_sound 27 rows cert up
#print axioms result
end Block27
