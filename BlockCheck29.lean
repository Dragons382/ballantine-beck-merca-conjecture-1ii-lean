module

public import BlockTools

/-! # BlockCheck29: proof of Ballantine–Beck–Merca Conjecture 1(ii). -/

@[expose] public section
open TripleFinite
namespace Block29
def b0 : List (List ℕ) := [[29], [1, 1, 27], [1, 3, 25], [1, 5, 23], [1, 7, 21], [1, 9, 19], [1, 11, 17], [1, 13, 15], [3, 3, 23], [3, 5, 21], [3, 7, 19], [3, 9, 17], [5, 5, 19], [3, 11, 15], [3, 13, 13], [5, 7, 17], [5, 9, 15], [5, 11, 13], [7, 7, 15], [7, 9, 13]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v0 : b0.all (validOddRow 29) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c0 : b0.map signature = [0, 1000000000000000270000000000729, 1000000000000000750000000005625, 1000000000000001150000000013225, 1000000000000001470000000021609, 1000000000000001710000000029241, 1000000000000001870000000034969, 1000000000000001950000000038025, 1000000000000002070000000042849, 1000000000000003150000000099225, 1000000000000003990000000159201, 1000000000000004590000000210681, 1000000000000004750000000225625, 1000000000000004950000000245025, 1000000000000005070000000257049, 1000000000000005950000000354025, 1000000000000006750000000455625, 1000000000000007150000000511225, 1000000000000007350000000540225, 1000000000000008190000000670761] := by cbv
theorem len0 : b0.length=20 := by rfl
def b1 : List (List ℕ) := [[7, 11, 11], [9, 9, 11], [1, 1, 1, 1, 25], [1, 1, 1, 3, 23], [1, 1, 1, 5, 21], [1, 1, 1, 7, 19], [1, 1, 3, 3, 21], [1, 1, 1, 9, 17], [1, 1, 1, 11, 15], [1, 1, 1, 13, 13], [1, 1, 3, 5, 19], [1, 3, 3, 3, 19], [1, 1, 3, 7, 17], [1, 1, 5, 5, 17], [1, 1, 3, 9, 15], [1, 1, 3, 11, 13], [1, 3, 3, 5, 17], [1, 1, 5, 7, 15], [3, 3, 3, 3, 17], [1, 1, 5, 9, 13]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v1 : b1.all (validOddRow 29) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c1 : b1.map signature = [1000000000000008470000000717409, 1000000000000008910000000793881, 10000000000000001540000000003754, 10000000000000002860000000015898, 10000000000000003940000000034474, 10000000000000004780000000054298, 10000000000000004860000000052218, 10000000000000005380000000071338, 10000000000000005740000000082714, 10000000000000005860000000086698, 10000000000000006460000000106618, 10000000000000007380000000098442, 10000000000000007660000000162202, 10000000000000008420000000211114, 10000000000000008460000000206298, 10000000000000008860000000230458, 10000000000000009340000000168442, 10000000000000009820000000311674, 10000000000000010260000000143370, 10000000000000010660000000382378] := by cbv
theorem len1 : b1.length=20 := by rfl
def b2 : List (List ℕ) := [[1, 3, 3, 7, 15], [1, 1, 5, 11, 11], [1, 1, 7, 7, 13], [1, 3, 5, 5, 15], [1, 3, 3, 9, 13], [1, 3, 3, 11, 11], [1, 1, 7, 9, 11], [3, 3, 3, 5, 15], [1, 1, 9, 9, 9], [1, 3, 5, 7, 13], [1, 3, 5, 9, 11], [1, 5, 5, 5, 13], [3, 3, 3, 7, 13], [1, 3, 7, 7, 11], [3, 3, 3, 9, 11], [3, 3, 5, 5, 13], [1, 3, 7, 9, 9], [1, 5, 5, 7, 11], [1, 5, 5, 9, 9], [3, 3, 5, 7, 11]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v2 : b2.all (validOddRow 29) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c2 : b2.map signature = [10000000000000010740000000236682, 10000000000000010940000000407674, 10000000000000011260000000443962, 10000000000000011500000000261850, 10000000000000011580000000284922, 10000000000000011860000000302218, 10000000000000011980000000519898, 10000000000000012420000000213354, 10000000000000012420000000571050, 10000000000000012940000000346522, 10000000000000013660000000395578, 10000000000000013700000000347050, 10000000000000013860000000277290, 10000000000000014260000000435082, 10000000000000014580000000314442, 10000000000000014620000000286714, 10000000000000014700000000468378, 10000000000000015020000000417754, 10000000000000015460000000444586, 10000000000000015940000000347242] := by cbv
theorem len2 : b2.length=20 := by rfl
def b3 : List (List ℕ) := [[1, 5, 7, 7, 9], [3, 3, 5, 9, 9], [1, 7, 7, 7, 7], [3, 5, 5, 5, 11], [3, 3, 7, 7, 9], [3, 5, 5, 7, 9], [3, 5, 7, 7, 7], [5, 5, 5, 5, 9], [5, 5, 5, 7, 7], [1, 1, 1, 1, 1, 1, 23], [1, 1, 1, 1, 1, 3, 21], [1, 1, 1, 1, 1, 5, 19], [1, 1, 1, 1, 3, 3, 19], [1, 1, 1, 1, 1, 7, 17], [1, 1, 1, 1, 1, 9, 15], [1, 1, 1, 1, 1, 11, 13], [1, 1, 1, 1, 3, 5, 17], [1, 1, 1, 3, 3, 3, 17], [1, 1, 1, 1, 3, 7, 15], [1, 1, 1, 1, 5, 5, 15]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v3 : b3.all (validOddRow 29) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c3 : b3.map signature = [10000000000000016060000000467770, 10000000000000016380000000370170, 10000000000000016660000000485002, 10000000000000016700000000341050, 10000000000000016980000000395082, 10000000000000017740000000379546, 10000000000000018340000000395626, 10000000000000018500000000366250, 10000000000000019100000000379450, 35000000000000003650000000007955, 35000000000000005650000000024355, 35000000000000007250000000048995, 35000000000000008170000000057835, 35000000000000008450000000074195, 35000000000000009250000000094195, 35000000000000009650000000105155, 35000000000000010130000000107171, 35000000000000011050000000096043, 35000000000000011530000000154891, 35000000000000012290000000189779] := by cbv
theorem len3 : b3.length=20 := by rfl
def b4 : List (List ℕ) := [[1, 1, 1, 1, 3, 9, 13], [1, 1, 1, 1, 3, 11, 11], [1, 1, 1, 3, 3, 5, 15], [1, 1, 1, 1, 5, 7, 13], [1, 1, 3, 3, 3, 3, 15], [1, 1, 1, 1, 5, 9, 11], [1, 1, 1, 3, 3, 7, 13], [1, 1, 1, 1, 7, 7, 11], [1, 1, 1, 3, 3, 9, 11], [1, 1, 1, 3, 5, 5, 13], [1, 1, 1, 1, 7, 9, 9], [1, 1, 3, 3, 3, 5, 13], [1, 1, 1, 3, 5, 7, 11], [1, 1, 1, 3, 5, 9, 9], [1, 3, 3, 3, 3, 3, 13], [1, 1, 1, 5, 5, 5, 11], [1, 1, 3, 3, 3, 7, 11], [1, 1, 1, 3, 7, 7, 9], [1, 1, 3, 3, 3, 9, 9], [1, 1, 3, 3, 5, 5, 11]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v4 : b4.all (validOddRow 29) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c4 : b4.map signature = [35000000000000012370000000188515, 35000000000000012650000000200555, 35000000000000013210000000152923, 35000000000000013730000000263411, 35000000000000014130000000129699, 35000000000000014450000000305795, 35000000000000014650000000204283, 35000000000000015050000000348875, 35000000000000015370000000233995, 35000000000000015410000000221123, 35000000000000015490000000380755, 35000000000000016330000000181579, 35000000000000016730000000276251, 35000000000000017170000000296995, 35000000000000017250000000152595, 35000000000000017490000000275939, 35000000000000017650000000223843, 35000000000000017770000000323947, 35000000000000018090000000239787, 35000000000000018410000000229483] := by cbv
theorem len4 : b4.length=20 := by rfl
def b5 : List (List ℕ) := [[1, 1, 1, 5, 5, 7, 9], [1, 1, 1, 5, 7, 7, 7], [1, 3, 3, 3, 3, 5, 11], [1, 1, 3, 3, 5, 7, 9], [1, 1, 3, 3, 7, 7, 7], [1, 1, 3, 5, 5, 5, 9], [3, 3, 3, 3, 3, 3, 11], [1, 3, 3, 3, 3, 7, 9], [1, 1, 3, 5, 5, 7, 7], [1, 3, 3, 3, 5, 5, 9], [1, 1, 5, 5, 5, 5, 7], [1, 3, 3, 3, 5, 7, 7], [3, 3, 3, 3, 3, 5, 9], [1, 3, 3, 5, 5, 5, 7], [3, 3, 3, 3, 3, 7, 7], [1, 3, 5, 5, 5, 5, 5], [3, 3, 3, 3, 5, 5, 7], [3, 3, 3, 5, 5, 5, 5], [1, 1, 1, 1, 1, 1, 1, 1, 21], [1, 1, 1, 1, 1, 1, 1, 3, 19]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v5 : b5.all (validOddRow 29) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c5 : b5.map signature = [35000000000000018530000000313523, 35000000000000019130000000330875, 35000000000000019330000000191539, 35000000000000019450000000262075, 35000000000000020050000000279235, 35000000000000020210000000257923, 35000000000000020250000000161595, 35000000000000020370000000218115, 35000000000000020810000000271307, 35000000000000021130000000217867, 35000000000000021570000000263699, 35000000000000021730000000230035, 35000000000000022050000000184275, 35000000000000022490000000225307, 35000000000000022650000000194715, 35000000000000023250000000219875, 35000000000000023410000000192355, 35000000000000024170000000188779, 84000000000000006440000000012404, 84000000000000008960000000030548] := by cbv
theorem len5 : b5.length=20 := by rfl
def b6 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 5, 17], [1, 1, 1, 1, 1, 1, 3, 3, 17], [1, 1, 1, 1, 1, 1, 1, 7, 15], [1, 1, 1, 1, 1, 1, 1, 9, 13], [1, 1, 1, 1, 1, 1, 1, 11, 11], [1, 1, 1, 1, 1, 1, 3, 5, 15], [1, 1, 1, 1, 1, 3, 3, 3, 15], [1, 1, 1, 1, 1, 1, 3, 7, 13], [1, 1, 1, 1, 1, 1, 3, 9, 11], [1, 1, 1, 1, 1, 1, 5, 5, 13], [1, 1, 1, 1, 1, 3, 3, 5, 13], [1, 1, 1, 1, 1, 1, 5, 7, 11], [1, 1, 1, 1, 1, 1, 5, 9, 9], [1, 1, 1, 1, 3, 3, 3, 3, 13], [1, 1, 1, 1, 1, 3, 3, 7, 11], [1, 1, 1, 1, 1, 1, 7, 7, 9], [1, 1, 1, 1, 1, 3, 3, 9, 9], [1, 1, 1, 1, 1, 3, 5, 5, 11], [1, 1, 1, 1, 3, 3, 3, 5, 11], [1, 1, 1, 1, 1, 3, 5, 7, 9]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v6 : b6.all (validOddRow 29) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c6 : b6.map signature = [84000000000000010920000000057204, 84000000000000011840000000059732, 84000000000000012320000000082964, 84000000000000013160000000101108, 84000000000000013440000000107604, 84000000000000014000000000101780, 84000000000000014920000000089524, 84000000000000015440000000139412, 84000000000000016160000000161108, 84000000000000016200000000163380, 84000000000000017120000000132884, 84000000000000017520000000212244, 84000000000000017960000000230516, 84000000000000018040000000112564, 84000000000000018440000000167732, 84000000000000018560000000259220, 84000000000000018880000000180820, 84000000000000019200000000178580, 84000000000000020120000000147764, 84000000000000020240000000208916] := by cbv
theorem len6 : b6.length=20 := by rfl
def b7 : List (List ℕ) := [[1, 1, 1, 1, 1, 3, 7, 7, 7], [1, 1, 1, 1, 1, 5, 5, 5, 9], [1, 1, 1, 3, 3, 3, 3, 3, 11], [1, 1, 1, 1, 3, 3, 3, 7, 9], [1, 1, 1, 1, 1, 5, 5, 7, 7], [1, 1, 1, 1, 3, 3, 5, 5, 9], [1, 1, 1, 1, 3, 3, 5, 7, 7], [1, 1, 1, 3, 3, 3, 3, 5, 9], [1, 1, 1, 1, 3, 5, 5, 5, 7], [1, 1, 1, 3, 3, 3, 3, 7, 7], [1, 1, 3, 3, 3, 3, 3, 3, 9], [1, 1, 1, 1, 5, 5, 5, 5, 5], [1, 1, 1, 3, 3, 3, 5, 5, 7], [1, 1, 1, 3, 3, 5, 5, 5, 5], [1, 1, 3, 3, 3, 3, 3, 5, 7], [1, 1, 3, 3, 3, 3, 5, 5, 5], [1, 3, 3, 3, 3, 3, 3, 3, 7], [1, 3, 3, 3, 3, 3, 3, 5, 5], [3, 3, 3, 3, 3, 3, 3, 3, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 19]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v7 : b7.all (validOddRow 29) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c7 : b7.map signature = [84000000000000020840000000226676, 84000000000000021000000000208820, 84000000000000021040000000124564, 84000000000000021160000000171316, 84000000000000021600000000222420, 84000000000000021920000000174740, 84000000000000022520000000186740, 84000000000000022840000000146740, 84000000000000023280000000184916, 84000000000000023440000000156628, 84000000000000023760000000124308, 84000000000000024040000000182004, 84000000000000024200000000156788, 84000000000000024960000000155348, 84000000000000025120000000133204, 84000000000000025880000000132724, 84000000000000026040000000113652, 84000000000000026800000000113620, 84000000000000027720000000097524, 165000000000000009750000000016365] := by cbv
theorem len7 : b7.length=20 := by rfl
def b8 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 17], [1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 15], [1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 15], [1, 1, 1, 1, 1, 1, 1, 1, 1, 7, 13], [1, 1, 1, 1, 1, 1, 1, 1, 1, 9, 11], [1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 13], [1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 13], [1, 1, 1, 1, 1, 1, 1, 1, 3, 7, 11], [1, 1, 1, 1, 1, 1, 1, 1, 3, 9, 9], [1, 1, 1, 1, 1, 1, 1, 1, 5, 5, 11], [1, 1, 1, 1, 1, 1, 1, 3, 3, 5, 11], [1, 1, 1, 1, 1, 1, 1, 1, 5, 7, 9], [1, 1, 1, 1, 1, 1, 1, 1, 7, 7, 7], [1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 11], [1, 1, 1, 1, 1, 1, 1, 3, 3, 7, 9], [1, 1, 1, 1, 1, 1, 1, 3, 5, 5, 9], [1, 1, 1, 1, 1, 1, 1, 3, 5, 7, 7], [1, 1, 1, 1, 1, 1, 3, 3, 3, 5, 9], [1, 1, 1, 1, 1, 1, 1, 5, 5, 5, 7], [1, 1, 1, 1, 1, 1, 3, 3, 3, 7, 7]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v8 : b8.all (validOddRow 29) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c8 : b8.map signature = [165000000000000012630000000034221, 165000000000000014790000000059709, 165000000000000015710000000058133, 165000000000000016230000000082461, 165000000000000016950000000095565, 165000000000000017910000000091533, 165000000000000018830000000079589, 165000000000000019230000000118101, 165000000000000019670000000128045, 165000000000000019990000000133869, 165000000000000020910000000109893, 165000000000000021030000000161373, 165000000000000021630000000179445, 165000000000000021830000000093149, 165000000000000021950000000129845, 165000000000000022710000000136653, 165000000000000023310000000148197, 165000000000000023630000000113957, 165000000000000024070000000148989, 165000000000000024230000000123005] := by cbv
theorem len8 : b8.length=20 := by rfl
def b9 : List (List ℕ) := [[1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 9], [1, 1, 1, 1, 1, 1, 3, 3, 5, 5, 7], [1, 1, 1, 1, 1, 1, 3, 5, 5, 5, 5], [1, 1, 1, 1, 1, 3, 3, 3, 3, 5, 7], [1, 1, 1, 1, 1, 3, 3, 3, 5, 5, 5], [1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 7], [1, 1, 1, 1, 3, 3, 3, 3, 3, 5, 5], [1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 5], [1, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 17], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 15], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 13], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 13], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 7, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 9, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 7, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 5, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 7, 7]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v9 : b9.all (validOddRow 29) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c9 : b9.map signature = [165000000000000024550000000096445, 165000000000000024990000000125397, 165000000000000025750000000125805, 165000000000000025910000000105965, 165000000000000026670000000106949, 165000000000000026830000000090181, 165000000000000027590000000091229, 165000000000000028510000000078133, 165000000000000029430000000067149, 286000000000000013420000000019294, 286000000000000016500000000035310, 286000000000000018700000000057310, 286000000000000019620000000053454, 286000000000000020020000000074734, 286000000000000020460000000081246, 286000000000000021700000000077710, 286000000000000022620000000067134, 286000000000000022740000000093486, 286000000000000023500000000103390, 286000000000000024100000000114190] := by cbv
theorem len9 : b9.length=20 := by rfl
def b10 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 5, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 7, 7], [1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 5, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 5, 5, 5], [1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 5, 7], [1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 5, 5, 5], [1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 7], [1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 5, 5], [1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 5], [1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 15], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 13], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 7, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 7, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 5, 7]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v10 : b10.all (validOddRow 29) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c10 : b10.map signature = [286000000000000024420000000085710, 286000000000000025020000000093630, 286000000000000025340000000072830, 286000000000000025780000000097966, 286000000000000026540000000099934, 286000000000000026700000000082398, 286000000000000027460000000084558, 286000000000000027620000000070094, 286000000000000028380000000071934, 286000000000000029300000000061550, 286000000000000030220000000052894, 455000000000000017290000000020839, 455000000000000020410000000033943, 455000000000000022490000000050999, 455000000000000023410000000046303, 455000000000000023530000000062023, 455000000000000025210000000061783, 455000000000000025810000000068287, 455000000000000026130000000053247, 455000000000000026570000000074279] := by cbv
theorem len10 : b10.length=20 := by rfl
def b11 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 5, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 5, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 5, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 5], [1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 13], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 9]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v11 : b11.all (validOddRow 29) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c11 : b11.map signature = [455000000000000027490000000062287, 455000000000000028250000000065335, 455000000000000028410000000053175, 455000000000000029170000000055519, 455000000000000030090000000047559, 455000000000000031010000000040943, 680000000000000021200000000020840, 680000000000000024200000000030440, 680000000000000026000000000041960] := by cbv
theorem len11 : b11.length=9 := by rfl
def rows : List (List ℕ) := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem cert : lowerCheck 29 rows=true := by
  simp only [lowerCheck,Bool.and_eq_true,rows,List.all_append,List.map_append,v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,Bool.true_and]
  cbv
theorem rlen : rows.length=229 := by simp only [rows,List.length_append,len0,len1,len2,len3,len4,len5,len6,len7,len8,len9,len10,len11] <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s0 : (longSegment 29 0).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s1 : (longSegment 29 1).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s2 : (longSegment 29 2).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s3 : (longSegment 29 3).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s4 : (longSegment 29 4).length=94 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s5 : (longSegment 29 5).length=59 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s6 : (longSegment 29 6).length=8 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s7 : (longSegment 29 7).length=0 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s8 : (longSegment 29 8).length=0 := by rw [longSegment_empty 29 8 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s9 : (longSegment 29 9).length=0 := by rw [longSegment_empty 29 9 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s10 : (longSegment 29 10).length=0 := by rw [longSegment_empty 29 10 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s11 : (longSegment 29 11).length=0 := by rw [longSegment_empty 29 11 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s12 : (longSegment 29 12).length=0 := by rw [longSegment_empty 29 12 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s13 : (longSegment 29 13).length=0 := by rw [longSegment_empty 29 13 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s14 : (longSegment 29 14).length=0 := by rw [longSegment_empty 29 14 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s15 : (longSegment 29 15).length=0 := by rw [longSegment_empty 29 15 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s16 : (longSegment 29 16).length=0 := by rw [longSegment_empty 29 16 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s17 : (longSegment 29 17).length=0 := by rw [longSegment_empty 29 17 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s18 : (longSegment 29 18).length=0 := by rw [longSegment_empty 29 18 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s19 : (longSegment 29 19).length=0 := by rw [longSegment_empty 29 19 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s20 : (longSegment 29 20).length=0 := by rw [longSegment_empty 29 20 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s21 : (longSegment 29 21).length=0 := by rw [longSegment_empty 29 21 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s22 : (longSegment 29 22).length=0 := by rw [longSegment_empty 29 22 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s23 : (longSegment 29 23).length=0 := by rw [longSegment_empty 29 23 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s24 : (longSegment 29 24).length=0 := by rw [longSegment_empty 29 24 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s25 : (longSegment 29 25).length=0 := by rw [longSegment_empty 29 25 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s26 : (longSegment 29 26).length=0 := by rw [longSegment_empty 29 26 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s27 : (longSegment 29 27).length=0 := by rw [longSegment_empty 29 27 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s28 : (longSegment 29 28).length=0 := by rw [longSegment_empty 29 28 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s29 : (longSegment 29 29).length=0 := by rw [longSegment_empty 29 29 (by decide)]; rfl
theorem q0 : ((List.range 0).flatMap (longSegment 29)).length=0 := rfl
theorem q1 : ((List.range 1).flatMap (longSegment 29)).length=0 := by
  change ((List.range (0+1)).flatMap (longSegment 29)).length=_
  rw [range_count_succ,q0,s0]
theorem q2 : ((List.range 2).flatMap (longSegment 29)).length=0 := by
  change ((List.range (1+1)).flatMap (longSegment 29)).length=_
  rw [range_count_succ,q1,s1]
theorem q3 : ((List.range 3).flatMap (longSegment 29)).length=0 := by
  change ((List.range (2+1)).flatMap (longSegment 29)).length=_
  rw [range_count_succ,q2,s2]
theorem q4 : ((List.range 4).flatMap (longSegment 29)).length=0 := by
  change ((List.range (3+1)).flatMap (longSegment 29)).length=_
  rw [range_count_succ,q3,s3]
theorem q5 : ((List.range 5).flatMap (longSegment 29)).length=94 := by
  change ((List.range (4+1)).flatMap (longSegment 29)).length=_
  rw [range_count_succ,q4,s4]
theorem q6 : ((List.range 6).flatMap (longSegment 29)).length=153 := by
  change ((List.range (5+1)).flatMap (longSegment 29)).length=_
  rw [range_count_succ,q5,s5]
theorem q7 : ((List.range 7).flatMap (longSegment 29)).length=161 := by
  change ((List.range (6+1)).flatMap (longSegment 29)).length=_
  rw [range_count_succ,q6,s6]
theorem q8 : ((List.range 8).flatMap (longSegment 29)).length=161 := by
  change ((List.range (7+1)).flatMap (longSegment 29)).length=_
  rw [range_count_succ,q7,s7]
theorem q9 : ((List.range 9).flatMap (longSegment 29)).length=161 := by
  change ((List.range (8+1)).flatMap (longSegment 29)).length=_
  rw [range_count_succ,q8,s8]
theorem q10 : ((List.range 10).flatMap (longSegment 29)).length=161 := by
  change ((List.range (9+1)).flatMap (longSegment 29)).length=_
  rw [range_count_succ,q9,s9]
theorem q11 : ((List.range 11).flatMap (longSegment 29)).length=161 := by
  change ((List.range (10+1)).flatMap (longSegment 29)).length=_
  rw [range_count_succ,q10,s10]
theorem q12 : ((List.range 12).flatMap (longSegment 29)).length=161 := by
  change ((List.range (11+1)).flatMap (longSegment 29)).length=_
  rw [range_count_succ,q11,s11]
theorem q13 : ((List.range 13).flatMap (longSegment 29)).length=161 := by
  change ((List.range (12+1)).flatMap (longSegment 29)).length=_
  rw [range_count_succ,q12,s12]
theorem q14 : ((List.range 14).flatMap (longSegment 29)).length=161 := by
  change ((List.range (13+1)).flatMap (longSegment 29)).length=_
  rw [range_count_succ,q13,s13]
theorem q15 : ((List.range 15).flatMap (longSegment 29)).length=161 := by
  change ((List.range (14+1)).flatMap (longSegment 29)).length=_
  rw [range_count_succ,q14,s14]
theorem q16 : ((List.range 16).flatMap (longSegment 29)).length=161 := by
  change ((List.range (15+1)).flatMap (longSegment 29)).length=_
  rw [range_count_succ,q15,s15]
theorem q17 : ((List.range 17).flatMap (longSegment 29)).length=161 := by
  change ((List.range (16+1)).flatMap (longSegment 29)).length=_
  rw [range_count_succ,q16,s16]
theorem q18 : ((List.range 18).flatMap (longSegment 29)).length=161 := by
  change ((List.range (17+1)).flatMap (longSegment 29)).length=_
  rw [range_count_succ,q17,s17]
theorem q19 : ((List.range 19).flatMap (longSegment 29)).length=161 := by
  change ((List.range (18+1)).flatMap (longSegment 29)).length=_
  rw [range_count_succ,q18,s18]
theorem q20 : ((List.range 20).flatMap (longSegment 29)).length=161 := by
  change ((List.range (19+1)).flatMap (longSegment 29)).length=_
  rw [range_count_succ,q19,s19]
theorem q21 : ((List.range 21).flatMap (longSegment 29)).length=161 := by
  change ((List.range (20+1)).flatMap (longSegment 29)).length=_
  rw [range_count_succ,q20,s20]
theorem q22 : ((List.range 22).flatMap (longSegment 29)).length=161 := by
  change ((List.range (21+1)).flatMap (longSegment 29)).length=_
  rw [range_count_succ,q21,s21]
theorem q23 : ((List.range 23).flatMap (longSegment 29)).length=161 := by
  change ((List.range (22+1)).flatMap (longSegment 29)).length=_
  rw [range_count_succ,q22,s22]
theorem q24 : ((List.range 24).flatMap (longSegment 29)).length=161 := by
  change ((List.range (23+1)).flatMap (longSegment 29)).length=_
  rw [range_count_succ,q23,s23]
theorem q25 : ((List.range 25).flatMap (longSegment 29)).length=161 := by
  change ((List.range (24+1)).flatMap (longSegment 29)).length=_
  rw [range_count_succ,q24,s24]
theorem q26 : ((List.range 26).flatMap (longSegment 29)).length=161 := by
  change ((List.range (25+1)).flatMap (longSegment 29)).length=_
  rw [range_count_succ,q25,s25]
theorem q27 : ((List.range 27).flatMap (longSegment 29)).length=161 := by
  change ((List.range (26+1)).flatMap (longSegment 29)).length=_
  rw [range_count_succ,q26,s26]
theorem q28 : ((List.range 28).flatMap (longSegment 29)).length=161 := by
  change ((List.range (27+1)).flatMap (longSegment 29)).length=_
  rw [range_count_succ,q27,s27]
theorem q29 : ((List.range 29).flatMap (longSegment 29)).length=161 := by
  change ((List.range (28+1)).flatMap (longSegment 29)).length=_
  rw [range_count_succ,q28,s28]
theorem q30 : ((List.range 30).flatMap (longSegment 29)).length=161 := by
  change ((List.range (29+1)).flatMap (longSegment 29)).length=_
  rw [range_count_succ,q29,s29]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem single : (singletonProducts 29).length=67 := by
  unfold singletonProducts codes
  rw [show (tuples (fun _ => True) 0 3 29 1).map List.prod = [27, 52, 75, 96, 115, 132, 147, 160, 171, 180, 187, 192, 195, 196, 100, 144, 184, 220, 252, 280, 304, 324, 340, 352, 360, 364, 207, 264, 315, 360, 399, 432, 459, 480, 495, 504, 507, 336, 400, 456, 504, 544, 576, 600, 616, 624, 475, 540, 595, 640, 675, 700, 715, 720, 612, 672, 720, 756, 780, 792, 735, 784, 819, 840, 847, 832, 864, 880, 891, 900] from by cbv]
  have hsort : ([27, 52, 75, 96, 115, 132, 147, 160, 171, 180, 187, 192, 195, 196, 100, 144, 184, 220, 252, 280, 304, 324, 340, 352, 360, 364, 207, 264, 315, 360, 399, 432, 459, 480, 495, 504, 507, 336, 400, 456, 504, 544, 576, 600, 616, 624, 475, 540, 595, 640, 675, 700, 715, 720, 612, 672, 720, 756, 780, 792, 735, 784, 819, 840, 847, 832, 864, 880, 891, 900] : List ℕ).mergeSort (·≤·) = [27, 52, 75, 96, 100, 115, 132, 144, 147, 160, 171, 180, 184, 187, 192, 195, 196, 207, 220, 252, 264, 280, 304, 315, 324, 336, 340, 352, 360, 360, 364, 399, 400, 432, 456, 459, 475, 480, 495, 504, 504, 507, 540, 544, 576, 595, 600, 612, 616, 624, 640, 672, 675, 700, 715, 720, 720, 735, 756, 780, 784, 792, 819, 832, 840, 847, 864, 880, 891, 900] := by
    apply List.Perm.eq_of_pairwise (fun a b _ _ h1 h2=>Nat.le_antisymm h1 h2)
    · exact List.sortedLE_mergeSort.pairwise
    · decide
    · exact (List.mergeSort_perm _ _).trans (by decide)
  rw [hsort]
  cbv
theorem up : 1+(longStrict 29).length+(singletonProducts 29).length≤rows.length := by rw [longStrict_length,q30,single,rlen]
theorem result : Arxiv.«2408.13346».distinctCount 3 29 ≤ Arxiv.«2408.13346».oddCount 3 29 := fastSmall_sound 29 rows cert up
#print axioms result
end Block29
