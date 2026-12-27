module

public import BlockTools

/-! # BlockCheck28: proof of Ballantine–Beck–Merca Conjecture 1(ii). -/

@[expose] public section
open TripleFinite
namespace Block28
def b0 : List (List ℕ) := [[13, 15], [1, 1, 1, 25], [1, 1, 3, 23], [1, 1, 5, 21], [1, 1, 7, 19], [1, 3, 3, 21], [1, 1, 9, 17], [1, 1, 11, 15], [1, 1, 13, 13], [1, 3, 5, 19], [3, 3, 3, 19], [1, 3, 7, 17], [1, 3, 9, 15], [1, 5, 5, 17], [1, 3, 11, 13], [3, 3, 5, 17], [1, 5, 7, 15], [1, 5, 9, 13], [3, 3, 7, 15], [1, 5, 11, 11]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v0 : b0.all (validOddRow 28) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c0 : b0.map signature = [0, 4000000000000000760000000001876, 4000000000000001640000000010060, 4000000000000002360000000022516, 4000000000000002920000000035788, 4000000000000003240000000043740, 4000000000000003320000000047188, 4000000000000003560000000054796, 4000000000000003640000000057460, 4000000000000004520000000093724, 4000000000000005400000000088452, 4000000000000005480000000144652, 4000000000000006120000000185004, 4000000000000006200000000195700, 4000000000000006440000000207100, 4000000000000007080000000155484, 4000000000000007400000000293500, 4000000000000008120000000362164, 4000000000000008280000000220644, 4000000000000008360000000386716] := by cbv
theorem len0 : b0.length=20 := by rfl
def b1 : List (List ℕ) := [[1, 7, 7, 13], [3, 5, 5, 15], [3, 3, 9, 13], [3, 3, 11, 11], [1, 7, 9, 11], [1, 9, 9, 9], [3, 5, 7, 13], [3, 5, 9, 11], [5, 5, 5, 13], [3, 7, 7, 11], [3, 7, 9, 9], [5, 5, 7, 11], [5, 5, 9, 9], [5, 7, 7, 9], [7, 7, 7, 7], [1, 1, 1, 1, 1, 23], [1, 1, 1, 1, 3, 21], [1, 1, 1, 1, 5, 19], [1, 1, 1, 3, 3, 19], [1, 1, 1, 1, 7, 17]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v1 : b1.all (validOddRow 28) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c1 : b1.map signature = [4000000000000008680000000424732, 4000000000000009000000000247500, 4000000000000009000000000266652, 4000000000000009240000000283140, 4000000000000009320000000499948, 4000000000000009720000000551124, 4000000000000010280000000330604, 4000000000000010920000000378684, 4000000000000011000000000332500, 4000000000000011480000000418852, 4000000000000011880000000451980, 4000000000000012200000000402700, 4000000000000012600000000429300, 4000000000000013160000000452956, 4000000000000013720000000470596, 20000000000000002400000000005300, 20000000000000004000000000018580, 20000000000000005280000000038420, 20000000000000006160000000050116, 20000000000000006240000000058676] := by cbv
theorem len1 : b1.length=20 := by rfl
def b2 : List (List ℕ) := [[1, 1, 1, 1, 9, 15], [1, 1, 1, 1, 11, 13], [1, 1, 1, 3, 5, 17], [1, 1, 3, 3, 3, 17], [1, 1, 1, 3, 7, 15], [1, 1, 1, 3, 9, 13], [1, 1, 1, 5, 5, 15], [1, 1, 1, 3, 11, 11], [1, 1, 3, 3, 5, 15], [1, 1, 1, 5, 7, 13], [1, 3, 3, 3, 3, 15], [1, 1, 1, 5, 9, 11], [1, 1, 3, 3, 7, 13], [1, 1, 1, 7, 7, 11], [1, 1, 3, 3, 9, 11], [1, 1, 3, 5, 5, 13], [1, 1, 1, 7, 9, 9], [1, 3, 3, 3, 5, 13], [1, 1, 3, 5, 7, 11], [1, 1, 3, 5, 9, 9]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v2 : b2.all (validOddRow 28) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c2 : b2.map signature = [20000000000000006880000000074740, 20000000000000007200000000083540, 20000000000000007840000000096148, 20000000000000008720000000087364, 20000000000000009040000000140548, 20000000000000009760000000171796, 20000000000000009760000000177076, 20000000000000010000000000182980, 20000000000000010640000000142180, 20000000000000011040000000248948, 20000000000000011520000000120852, 20000000000000011680000000290260, 20000000000000011920000000191524, 20000000000000012240000000333956, 20000000000000012560000000220036, 20000000000000012640000000209620, 20000000000000012640000000365620, 20000000000000013520000000171652, 20000000000000013840000000263908, 20000000000000014240000000284308] := by cbv
theorem len2 : b2.length=20 := by rfl
def b3 : List (List ℕ) := [[3, 3, 3, 3, 3, 13], [1, 1, 5, 5, 5, 11], [1, 3, 3, 3, 7, 11], [1, 1, 3, 7, 7, 9], [1, 3, 3, 3, 9, 9], [1, 3, 3, 5, 5, 11], [1, 1, 5, 5, 7, 9], [1, 1, 5, 7, 7, 7], [3, 3, 3, 3, 5, 11], [1, 3, 3, 5, 7, 9], [1, 3, 3, 7, 7, 7], [1, 3, 5, 5, 5, 9], [3, 3, 3, 3, 7, 9], [1, 3, 5, 5, 7, 7], [3, 3, 3, 5, 5, 9], [1, 5, 5, 5, 5, 7], [3, 3, 3, 5, 7, 7], [3, 3, 5, 5, 5, 7], [3, 5, 5, 5, 5, 5], [1, 1, 1, 1, 1, 1, 1, 21]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v3 : b3.all (validOddRow 28) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c3 : b3.map signature = [20000000000000014400000000144180, 20000000000000014560000000264596, 20000000000000014720000000212884, 20000000000000014800000000311620, 20000000000000015120000000228420, 20000000000000015440000000219460, 20000000000000015520000000302068, 20000000000000016080000000319652, 20000000000000016320000000182772, 20000000000000016400000000251812, 20000000000000016960000000269140, 20000000000000017120000000248404, 20000000000000017280000000208980, 20000000000000017680000000261892, 20000000000000018000000000209412, 20000000000000018400000000254900, 20000000000000018560000000221620, 20000000000000019280000000217444, 20000000000000020000000000212500, 56000000000000004760000000009296] := by cbv
theorem len3 : b3.length=20 := by rfl
def b4 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 3, 19], [1, 1, 1, 1, 1, 1, 5, 17], [1, 1, 1, 1, 1, 3, 3, 17], [1, 1, 1, 1, 1, 1, 7, 15], [1, 1, 1, 1, 1, 1, 9, 13], [1, 1, 1, 1, 1, 1, 11, 11], [1, 1, 1, 1, 1, 3, 5, 15], [1, 1, 1, 1, 3, 3, 3, 15], [1, 1, 1, 1, 1, 3, 7, 13], [1, 1, 1, 1, 1, 3, 9, 11], [1, 1, 1, 1, 1, 5, 5, 13], [1, 1, 1, 1, 3, 3, 5, 13], [1, 1, 1, 1, 1, 5, 7, 11], [1, 1, 1, 1, 1, 5, 9, 9], [1, 1, 1, 3, 3, 3, 3, 13], [1, 1, 1, 1, 3, 3, 7, 11], [1, 1, 1, 1, 1, 7, 7, 9], [1, 1, 1, 1, 3, 3, 9, 9], [1, 1, 1, 1, 3, 5, 5, 11], [1, 1, 1, 3, 3, 3, 5, 11]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v4 : b4.all (validOddRow 28) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c4 : b4.map signature = [56000000000000006920000000025064, 56000000000000008600000000048080, 56000000000000009480000000052904, 56000000000000009800000000070280, 56000000000000010520000000085904, 56000000000000010760000000091496, 56000000000000011400000000092600, 56000000000000012280000000082192, 56000000000000012680000000128024, 56000000000000013320000000148424, 56000000000000013400000000153200, 56000000000000014280000000124232, 56000000000000014600000000201080, 56000000000000015000000000218960, 56000000000000015160000000105376, 56000000000000015480000000157904, 56000000000000015560000000247976, 56000000000000015880000000170536, 56000000000000016200000000169640, 56000000000000017080000000140032] := by cbv
theorem len4 : b4.length=20 := by rfl
def b5 : List (List ℕ) := [[1, 1, 1, 1, 3, 5, 7, 9], [1, 1, 1, 1, 3, 7, 7, 7], [1, 1, 1, 1, 5, 5, 5, 9], [1, 1, 3, 3, 3, 3, 3, 11], [1, 1, 1, 3, 3, 3, 7, 9], [1, 1, 1, 1, 5, 5, 7, 7], [1, 1, 1, 3, 3, 5, 5, 9], [1, 1, 1, 3, 3, 5, 7, 7], [1, 1, 3, 3, 3, 3, 5, 9], [1, 1, 1, 3, 5, 5, 5, 7], [1, 1, 3, 3, 3, 3, 7, 7], [1, 3, 3, 3, 3, 3, 3, 9], [1, 1, 1, 5, 5, 5, 5, 5], [1, 1, 3, 3, 3, 5, 5, 7], [1, 1, 3, 3, 5, 5, 5, 5], [1, 3, 3, 3, 3, 3, 5, 7], [1, 3, 3, 3, 3, 5, 5, 5], [3, 3, 3, 3, 3, 3, 3, 7], [3, 3, 3, 3, 3, 3, 5, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 19]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v5 : b5.all (validOddRow 28) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c5 : b5.map signature = [56000000000000017160000000199640, 56000000000000017720000000217520, 56000000000000017880000000200240, 56000000000000017960000000117976, 56000000000000018040000000163120, 56000000000000018440000000213896, 56000000000000018760000000167176, 56000000000000019320000000179168, 56000000000000019640000000140128, 56000000000000020040000000177848, 56000000000000020200000000149944, 56000000000000020520000000118584, 56000000000000020760000000175376, 56000000000000020920000000150544, 56000000000000021640000000149480, 56000000000000021800000000127720, 56000000000000022520000000127552, 56000000000000022680000000108864, 56000000000000023400000000109080, 120000000000000007680000000013080] := by cbv
theorem len5 : b5.length=20 := by rfl
def b6 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 1, 3, 17], [1, 1, 1, 1, 1, 1, 1, 1, 5, 15], [1, 1, 1, 1, 1, 1, 1, 3, 3, 15], [1, 1, 1, 1, 1, 1, 1, 1, 7, 13], [1, 1, 1, 1, 1, 1, 1, 1, 9, 11], [1, 1, 1, 1, 1, 1, 1, 3, 5, 13], [1, 1, 1, 1, 1, 1, 3, 3, 3, 13], [1, 1, 1, 1, 1, 1, 1, 3, 7, 11], [1, 1, 1, 1, 1, 1, 1, 3, 9, 9], [1, 1, 1, 1, 1, 1, 1, 5, 5, 11], [1, 1, 1, 1, 1, 1, 3, 3, 5, 11], [1, 1, 1, 1, 1, 1, 1, 5, 7, 9], [1, 1, 1, 1, 1, 1, 1, 7, 7, 7], [1, 1, 1, 1, 1, 3, 3, 3, 3, 11], [1, 1, 1, 1, 1, 1, 3, 3, 7, 9], [1, 1, 1, 1, 1, 1, 3, 5, 5, 9], [1, 1, 1, 1, 1, 1, 3, 5, 7, 7], [1, 1, 1, 1, 1, 3, 3, 3, 5, 9], [1, 1, 1, 1, 1, 1, 5, 5, 5, 7], [1, 1, 1, 1, 1, 3, 3, 3, 7, 7]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v6 : b6.all (validOddRow 28) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c6 : b6.map signature = [120000000000000010240000000029208, 120000000000000012160000000052056, 120000000000000013040000000052280, 120000000000000013440000000072408, 120000000000000014080000000084120, 120000000000000015040000000084120, 120000000000000015920000000073592, 120000000000000016240000000109368, 120000000000000016640000000118808, 120000000000000016960000000125976, 120000000000000017840000000103160, 120000000000000017920000000153048, 120000000000000018480000000171192, 120000000000000018720000000087512, 120000000000000018800000000122552, 120000000000000019520000000129944, 120000000000000020080000000141432, 120000000000000020400000000108152, 120000000000000020800000000142680, 120000000000000020960000000117080] := by cbv
theorem len6 : b6.length=20 := by rfl
def b7 : List (List ℕ) := [[1, 1, 1, 1, 3, 3, 3, 3, 3, 9], [1, 1, 1, 1, 1, 3, 3, 5, 5, 7], [1, 1, 1, 1, 1, 3, 5, 5, 5, 5], [1, 1, 1, 1, 3, 3, 3, 3, 5, 7], [1, 1, 1, 1, 3, 3, 3, 5, 5, 5], [1, 1, 1, 3, 3, 3, 3, 3, 3, 7], [1, 1, 1, 3, 3, 3, 3, 3, 5, 5], [1, 1, 3, 3, 3, 3, 3, 3, 3, 5], [1, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 17], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 15], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 13], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 13], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 7, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 9, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 11], [1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 7, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 5, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 7, 7]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v7 : b7.all (validOddRow 28) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c7 : b7.map signature = [120000000000000021280000000091480, 120000000000000021680000000119864, 120000000000000022400000000120600, 120000000000000022560000000101144, 120000000000000023280000000102392, 120000000000000023440000000086008, 120000000000000024160000000087256, 120000000000000025040000000074680, 120000000000000025920000000064152, 220000000000000011000000000016060, 220000000000000013800000000030900, 220000000000000015800000000051100, 220000000000000016680000000048612, 220000000000000017000000000067060, 220000000000000017400000000073020, 220000000000000018600000000071940, 220000000000000019480000000062412, 220000000000000019560000000087060, 220000000000000020280000000097500, 220000000000000020840000000108196] := by cbv
theorem len7 : b7.length=20 := by rfl
def b8 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 5, 9], [1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 7, 7], [1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 9], [1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 5, 7], [1, 1, 1, 1, 1, 1, 1, 1, 5, 5, 5, 5], [1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 5, 7], [1, 1, 1, 1, 1, 1, 1, 3, 3, 5, 5, 5], [1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 7], [1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 5, 5], [1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 5], [1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 15], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 13], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 7, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 7, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 5, 7]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v8 : b8.all (validOddRow 28) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c8 : b8.map signature = [220000000000000021160000000080676, 220000000000000021720000000088428, 220000000000000022040000000068588, 220000000000000022440000000093108, 220000000000000023160000000095356, 220000000000000023320000000078204, 220000000000000024040000000080580, 220000000000000024200000000066500, 220000000000000024920000000068492, 220000000000000025800000000058580, 220000000000000026680000000050332, 364000000000000014560000000017836, 364000000000000017440000000030220, 364000000000000019360000000046156, 364000000000000020240000000042460, 364000000000000020320000000056428, 364000000000000021920000000057484, 364000000000000022480000000063772, 364000000000000022800000000049692, 364000000000000023200000000070060] := by cbv
theorem len8 : b8.length=20 := by rfl
def b9 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 5, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 5, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 5, 5], [1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 5], [1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 13], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 7, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 5, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 7]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v9 : b9.all (validOddRow 28) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c9 : b9.map signature = [364000000000000024080000000058684, 364000000000000024800000000061900, 364000000000000024960000000050124, 364000000000000025680000000052572, 364000000000000026560000000045036, 364000000000000027440000000038780, 560000000000000018200000000018200, 560000000000000021000000000027440, 560000000000000022680000000038360, 560000000000000023240000000042896, 560000000000000023560000000034576, 560000000000000024840000000042368, 560000000000000025560000000046136, 560000000000000025720000000036664] := by cbv
theorem len9 : b9.length=14 := by rfl
def rows : List (List ℕ) := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem cert : lowerCheck 28 rows=true := by
  simp only [lowerCheck,Bool.and_eq_true,rows,List.all_append,List.map_append,v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,Bool.true_and]
  cbv
theorem rlen : rows.length=194 := by simp only [rows,List.length_append,len0,len1,len2,len3,len4,len5,len6,len7,len8,len9] <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s0 : (longSegment 28 0).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s1 : (longSegment 28 1).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s2 : (longSegment 28 2).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s3 : (longSegment 28 3).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s4 : (longSegment 28 4).length=84 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s5 : (longSegment 28 5).length=45 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s6 : (longSegment 28 6).length=6 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s7 : (longSegment 28 7).length=0 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s8 : (longSegment 28 8).length=0 := by rw [longSegment_empty 28 8 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s9 : (longSegment 28 9).length=0 := by rw [longSegment_empty 28 9 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s10 : (longSegment 28 10).length=0 := by rw [longSegment_empty 28 10 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s11 : (longSegment 28 11).length=0 := by rw [longSegment_empty 28 11 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s12 : (longSegment 28 12).length=0 := by rw [longSegment_empty 28 12 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s13 : (longSegment 28 13).length=0 := by rw [longSegment_empty 28 13 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s14 : (longSegment 28 14).length=0 := by rw [longSegment_empty 28 14 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s15 : (longSegment 28 15).length=0 := by rw [longSegment_empty 28 15 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s16 : (longSegment 28 16).length=0 := by rw [longSegment_empty 28 16 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s17 : (longSegment 28 17).length=0 := by rw [longSegment_empty 28 17 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s18 : (longSegment 28 18).length=0 := by rw [longSegment_empty 28 18 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s19 : (longSegment 28 19).length=0 := by rw [longSegment_empty 28 19 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s20 : (longSegment 28 20).length=0 := by rw [longSegment_empty 28 20 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s21 : (longSegment 28 21).length=0 := by rw [longSegment_empty 28 21 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s22 : (longSegment 28 22).length=0 := by rw [longSegment_empty 28 22 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s23 : (longSegment 28 23).length=0 := by rw [longSegment_empty 28 23 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s24 : (longSegment 28 24).length=0 := by rw [longSegment_empty 28 24 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s25 : (longSegment 28 25).length=0 := by rw [longSegment_empty 28 25 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s26 : (longSegment 28 26).length=0 := by rw [longSegment_empty 28 26 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s27 : (longSegment 28 27).length=0 := by rw [longSegment_empty 28 27 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s28 : (longSegment 28 28).length=0 := by rw [longSegment_empty 28 28 (by decide)]; rfl
theorem q0 : ((List.range 0).flatMap (longSegment 28)).length=0 := rfl
theorem q1 : ((List.range 1).flatMap (longSegment 28)).length=0 := by
  change ((List.range (0+1)).flatMap (longSegment 28)).length=_
  rw [range_count_succ,q0,s0]
theorem q2 : ((List.range 2).flatMap (longSegment 28)).length=0 := by
  change ((List.range (1+1)).flatMap (longSegment 28)).length=_
  rw [range_count_succ,q1,s1]
theorem q3 : ((List.range 3).flatMap (longSegment 28)).length=0 := by
  change ((List.range (2+1)).flatMap (longSegment 28)).length=_
  rw [range_count_succ,q2,s2]
theorem q4 : ((List.range 4).flatMap (longSegment 28)).length=0 := by
  change ((List.range (3+1)).flatMap (longSegment 28)).length=_
  rw [range_count_succ,q3,s3]
theorem q5 : ((List.range 5).flatMap (longSegment 28)).length=84 := by
  change ((List.range (4+1)).flatMap (longSegment 28)).length=_
  rw [range_count_succ,q4,s4]
theorem q6 : ((List.range 6).flatMap (longSegment 28)).length=129 := by
  change ((List.range (5+1)).flatMap (longSegment 28)).length=_
  rw [range_count_succ,q5,s5]
theorem q7 : ((List.range 7).flatMap (longSegment 28)).length=135 := by
  change ((List.range (6+1)).flatMap (longSegment 28)).length=_
  rw [range_count_succ,q6,s6]
theorem q8 : ((List.range 8).flatMap (longSegment 28)).length=135 := by
  change ((List.range (7+1)).flatMap (longSegment 28)).length=_
  rw [range_count_succ,q7,s7]
theorem q9 : ((List.range 9).flatMap (longSegment 28)).length=135 := by
  change ((List.range (8+1)).flatMap (longSegment 28)).length=_
  rw [range_count_succ,q8,s8]
theorem q10 : ((List.range 10).flatMap (longSegment 28)).length=135 := by
  change ((List.range (9+1)).flatMap (longSegment 28)).length=_
  rw [range_count_succ,q9,s9]
theorem q11 : ((List.range 11).flatMap (longSegment 28)).length=135 := by
  change ((List.range (10+1)).flatMap (longSegment 28)).length=_
  rw [range_count_succ,q10,s10]
theorem q12 : ((List.range 12).flatMap (longSegment 28)).length=135 := by
  change ((List.range (11+1)).flatMap (longSegment 28)).length=_
  rw [range_count_succ,q11,s11]
theorem q13 : ((List.range 13).flatMap (longSegment 28)).length=135 := by
  change ((List.range (12+1)).flatMap (longSegment 28)).length=_
  rw [range_count_succ,q12,s12]
theorem q14 : ((List.range 14).flatMap (longSegment 28)).length=135 := by
  change ((List.range (13+1)).flatMap (longSegment 28)).length=_
  rw [range_count_succ,q13,s13]
theorem q15 : ((List.range 15).flatMap (longSegment 28)).length=135 := by
  change ((List.range (14+1)).flatMap (longSegment 28)).length=_
  rw [range_count_succ,q14,s14]
theorem q16 : ((List.range 16).flatMap (longSegment 28)).length=135 := by
  change ((List.range (15+1)).flatMap (longSegment 28)).length=_
  rw [range_count_succ,q15,s15]
theorem q17 : ((List.range 17).flatMap (longSegment 28)).length=135 := by
  change ((List.range (16+1)).flatMap (longSegment 28)).length=_
  rw [range_count_succ,q16,s16]
theorem q18 : ((List.range 18).flatMap (longSegment 28)).length=135 := by
  change ((List.range (17+1)).flatMap (longSegment 28)).length=_
  rw [range_count_succ,q17,s17]
theorem q19 : ((List.range 19).flatMap (longSegment 28)).length=135 := by
  change ((List.range (18+1)).flatMap (longSegment 28)).length=_
  rw [range_count_succ,q18,s18]
theorem q20 : ((List.range 20).flatMap (longSegment 28)).length=135 := by
  change ((List.range (19+1)).flatMap (longSegment 28)).length=_
  rw [range_count_succ,q19,s19]
theorem q21 : ((List.range 21).flatMap (longSegment 28)).length=135 := by
  change ((List.range (20+1)).flatMap (longSegment 28)).length=_
  rw [range_count_succ,q20,s20]
theorem q22 : ((List.range 22).flatMap (longSegment 28)).length=135 := by
  change ((List.range (21+1)).flatMap (longSegment 28)).length=_
  rw [range_count_succ,q21,s21]
theorem q23 : ((List.range 23).flatMap (longSegment 28)).length=135 := by
  change ((List.range (22+1)).flatMap (longSegment 28)).length=_
  rw [range_count_succ,q22,s22]
theorem q24 : ((List.range 24).flatMap (longSegment 28)).length=135 := by
  change ((List.range (23+1)).flatMap (longSegment 28)).length=_
  rw [range_count_succ,q23,s23]
theorem q25 : ((List.range 25).flatMap (longSegment 28)).length=135 := by
  change ((List.range (24+1)).flatMap (longSegment 28)).length=_
  rw [range_count_succ,q24,s24]
theorem q26 : ((List.range 26).flatMap (longSegment 28)).length=135 := by
  change ((List.range (25+1)).flatMap (longSegment 28)).length=_
  rw [range_count_succ,q25,s25]
theorem q27 : ((List.range 27).flatMap (longSegment 28)).length=135 := by
  change ((List.range (26+1)).flatMap (longSegment 28)).length=_
  rw [range_count_succ,q26,s26]
theorem q28 : ((List.range 28).flatMap (longSegment 28)).length=135 := by
  change ((List.range (27+1)).flatMap (longSegment 28)).length=_
  rw [range_count_succ,q27,s27]
theorem q29 : ((List.range 29).flatMap (longSegment 28)).length=135 := by
  change ((List.range (28+1)).flatMap (longSegment 28)).length=_
  rw [range_count_succ,q28,s28]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem single : (singletonProducts 28).length=58 := by
  unfold singletonProducts codes
  rw [show (tuples (fun _ => True) 0 3 28 1).map List.prod = [26, 50, 72, 92, 110, 126, 140, 152, 162, 170, 176, 180, 182, 96, 138, 176, 210, 240, 266, 288, 306, 320, 330, 336, 338, 198, 252, 300, 342, 378, 408, 432, 450, 462, 468, 320, 380, 432, 476, 512, 540, 560, 572, 576, 450, 510, 560, 600, 630, 650, 660, 576, 630, 672, 702, 720, 726, 686, 728, 756, 770, 768, 792, 800, 810] from by cbv]
  have hsort : ([26, 50, 72, 92, 110, 126, 140, 152, 162, 170, 176, 180, 182, 96, 138, 176, 210, 240, 266, 288, 306, 320, 330, 336, 338, 198, 252, 300, 342, 378, 408, 432, 450, 462, 468, 320, 380, 432, 476, 512, 540, 560, 572, 576, 450, 510, 560, 600, 630, 650, 660, 576, 630, 672, 702, 720, 726, 686, 728, 756, 770, 768, 792, 800, 810] : List ℕ).mergeSort (·≤·) = [26, 50, 72, 92, 96, 110, 126, 138, 140, 152, 162, 170, 176, 176, 180, 182, 198, 210, 240, 252, 266, 288, 300, 306, 320, 320, 330, 336, 338, 342, 378, 380, 408, 432, 432, 450, 450, 462, 468, 476, 510, 512, 540, 560, 560, 572, 576, 576, 600, 630, 630, 650, 660, 672, 686, 702, 720, 726, 728, 756, 768, 770, 792, 800, 810] := by
    apply List.Perm.eq_of_pairwise (fun a b _ _ h1 h2=>Nat.le_antisymm h1 h2)
    · exact List.sortedLE_mergeSort.pairwise
    · decide
    · exact (List.mergeSort_perm _ _).trans (by decide)
  rw [hsort]
  cbv
theorem up : 1+(longStrict 28).length+(singletonProducts 28).length≤rows.length := by rw [longStrict_length,q29,single,rlen]
theorem result : Arxiv.«2408.13346».distinctCount 3 28 ≤ Arxiv.«2408.13346».oddCount 3 28 := fastSmall_sound 28 rows cert up
#print axioms result
end Block28
