module

public import BlockTools

/-! # BlockCheck26: proof of Ballantine–Beck–Merca Conjecture 1(ii). -/

@[expose] public section
open TripleFinite
namespace Block26
def b0 : List (List ℕ) := [[13, 13], [1, 1, 1, 23], [1, 1, 3, 21], [1, 1, 5, 19], [1, 1, 7, 17], [1, 3, 3, 19], [1, 1, 9, 15], [1, 1, 11, 13], [1, 3, 5, 17], [3, 3, 3, 17], [1, 3, 7, 15], [1, 3, 9, 13], [1, 3, 11, 11], [1, 5, 5, 15], [3, 3, 5, 15], [1, 5, 7, 13], [1, 5, 9, 11], [3, 3, 7, 13], [1, 7, 7, 11], [3, 3, 9, 11]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v0 : b0.all (validOddRow 26) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c0 : b0.map signature = [0, 4000000000000000700000000001588, 4000000000000001500000000008388, 4000000000000002140000000018436, 4000000000000002620000000028660, 4000000000000002940000000035820, 4000000000000002940000000036756, 4000000000000003100000000041188, 4000000000000004060000000075076, 4000000000000004860000000070956, 4000000000000004860000000112716, 4000000000000005340000000139140, 4000000000000005500000000148588, 4000000000000005500000000152500, 4000000000000006300000000121500, 4000000000000006460000000220756, 4000000000000006940000000259876, 4000000000000007260000000166716, 4000000000000007420000000304780, 4000000000000007740000000192780] := by cbv
theorem len0 : b0.length=20 := by rfl
def b1 : List (List ℕ) := [[1, 7, 9, 9], [3, 5, 5, 13], [3, 5, 7, 11], [3, 5, 9, 9], [5, 5, 5, 11], [3, 7, 7, 9], [5, 5, 7, 9], [5, 7, 7, 7], [1, 1, 1, 1, 1, 21], [1, 1, 1, 1, 3, 19], [1, 1, 1, 1, 5, 17], [1, 1, 1, 3, 3, 17], [1, 1, 1, 1, 7, 15], [1, 1, 1, 1, 9, 13], [1, 1, 1, 1, 11, 11], [1, 1, 1, 3, 5, 15], [1, 1, 3, 3, 3, 15], [1, 1, 1, 3, 7, 13], [1, 1, 1, 3, 9, 11], [1, 1, 1, 5, 5, 13]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v1 : b1.all (validOddRow 26) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c1 : b1.map signature = [4000000000000007740000000335988, 4000000000000007900000000187300, 4000000000000008860000000239836, 4000000000000009180000000259524, 4000000000000009500000000242500, 4000000000000009660000000287532, 4000000000000010300000000279700, 4000000000000010780000000297724, 20000000000000002200000000004420, 20000000000000003640000000015220, 20000000000000004760000000030788, 20000000000000005560000000040180, 20000000000000005560000000045748, 20000000000000006040000000056260, 20000000000000006200000000060020, 20000000000000007000000000075028, 20000000000000007800000000068292, 20000000000000007960000000105940, 20000000000000008440000000123700, 20000000000000008600000000133508] := by cbv
theorem len1 : b1.length=20 := by rfl
def b2 : List (List ℕ) := [[1, 1, 3, 3, 5, 13], [1, 1, 1, 5, 7, 11], [1, 1, 1, 5, 9, 9], [1, 3, 3, 3, 3, 13], [1, 1, 3, 3, 7, 11], [1, 1, 1, 7, 7, 9], [1, 1, 3, 3, 9, 9], [1, 1, 3, 5, 5, 11], [1, 3, 3, 3, 5, 11], [1, 1, 3, 5, 7, 9], [1, 1, 3, 7, 7, 7], [1, 1, 5, 5, 5, 9], [3, 3, 3, 3, 3, 11], [1, 3, 3, 3, 7, 9], [1, 1, 5, 5, 7, 7], [1, 3, 3, 5, 5, 9], [1, 3, 3, 5, 7, 7], [3, 3, 3, 3, 5, 9], [1, 3, 5, 5, 5, 7], [3, 3, 3, 3, 7, 7]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v2 : b2.all (validOddRow 26) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c2 : b2.map signature = [20000000000000009400000000107572, 20000000000000009560000000179348, 20000000000000009880000000196420, 20000000000000010200000000091620, 20000000000000010360000000138820, 20000000000000010360000000226036, 20000000000000010680000000150516, 20000000000000011000000000152308, 20000000000000011800000000125092, 20000000000000011800000000181588, 20000000000000012280000000199684, 20000000000000012440000000183556, 20000000000000012600000000105300, 20000000000000012600000000147204, 20000000000000012920000000197300, 20000000000000013240000000152500, 20000000000000013720000000164452, 20000000000000014040000000127332, 20000000000000014360000000164116, 20000000000000014520000000136980] := by cbv
theorem len2 : b2.length=20 := by rfl
def b3 : List (List ℕ) := [[1, 5, 5, 5, 5, 5], [3, 3, 3, 5, 5, 7], [3, 3, 5, 5, 5, 5], [1, 1, 1, 1, 1, 1, 1, 19], [1, 1, 1, 1, 1, 1, 3, 17], [1, 1, 1, 1, 1, 1, 5, 15], [1, 1, 1, 1, 1, 3, 3, 15], [1, 1, 1, 1, 1, 1, 7, 13], [1, 1, 1, 1, 1, 1, 9, 11], [1, 1, 1, 1, 1, 3, 5, 13], [1, 1, 1, 1, 3, 3, 3, 13], [1, 1, 1, 1, 1, 3, 7, 11], [1, 1, 1, 1, 1, 3, 9, 9], [1, 1, 1, 1, 1, 5, 5, 11], [1, 1, 1, 1, 3, 3, 5, 11], [1, 1, 1, 1, 1, 5, 7, 9], [1, 1, 1, 1, 1, 7, 7, 7], [1, 1, 1, 3, 3, 3, 3, 11], [1, 1, 1, 1, 3, 3, 7, 9], [1, 1, 1, 1, 3, 5, 5, 9]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v3 : b3.all (validOddRow 26) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c3 : b3.map signature = [20000000000000015000000000162500, 20000000000000015160000000138436, 20000000000000015800000000138100, 56000000000000004340000000007616, 56000000000000006260000000020096, 56000000000000007700000000037520, 56000000000000008500000000041320, 56000000000000008660000000052976, 56000000000000009140000000061856, 56000000000000010100000000069920, 56000000000000010900000000062200, 56000000000000011060000000092456, 56000000000000011380000000100864, 56000000000000011700000000110720, 56000000000000012500000000090200, 56000000000000012500000000136880, 56000000000000012980000000155144, 56000000000000013300000000076720, 56000000000000013300000000108424, 56000000000000013940000000116960] := by cbv
theorem len3 : b3.length=20 := by rfl
def b4 : List (List ℕ) := [[1, 1, 1, 1, 3, 5, 7, 7], [1, 1, 1, 3, 3, 3, 5, 9], [1, 1, 1, 1, 5, 5, 5, 7], [1, 1, 1, 3, 3, 3, 7, 7], [1, 1, 3, 3, 3, 3, 3, 9], [1, 1, 1, 3, 3, 5, 5, 7], [1, 1, 1, 3, 5, 5, 5, 5], [1, 1, 3, 3, 3, 3, 5, 7], [1, 1, 3, 3, 3, 5, 5, 5], [1, 3, 3, 3, 3, 3, 3, 7], [1, 3, 3, 3, 3, 3, 5, 5], [3, 3, 3, 3, 3, 3, 3, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 17], [1, 1, 1, 1, 1, 1, 1, 1, 3, 15], [1, 1, 1, 1, 1, 1, 1, 1, 5, 13], [1, 1, 1, 1, 1, 1, 1, 3, 3, 13], [1, 1, 1, 1, 1, 1, 1, 1, 7, 11], [1, 1, 1, 1, 1, 1, 1, 1, 9, 9], [1, 1, 1, 1, 1, 1, 1, 3, 5, 11], [1, 1, 1, 1, 1, 1, 3, 3, 3, 11]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v4 : b4.all (validOddRow 26) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c4 : b4.map signature = [56000000000000014420000000128312, 56000000000000014740000000096952, 56000000000000015060000000130448, 56000000000000015220000000105616, 56000000000000015540000000081936, 56000000000000015860000000109160, 56000000000000016500000000110528, 56000000000000016660000000091840, 56000000000000017300000000093592, 56000000000000017460000000077976, 56000000000000018100000000079600, 56000000000000018900000000068040, 120000000000000006960000000010488, 120000000000000009200000000022808, 120000000000000010800000000039288, 120000000000000011600000000039512, 120000000000000011760000000052248, 120000000000000012080000000057080, 120000000000000013200000000060888, 120000000000000014000000000053432] := by cbv
theorem len4 : b4.length=20 := by rfl
def b5 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 3, 7, 9], [1, 1, 1, 1, 1, 1, 1, 5, 5, 9], [1, 1, 1, 1, 1, 1, 1, 5, 7, 7], [1, 1, 1, 1, 1, 1, 3, 3, 5, 9], [1, 1, 1, 1, 1, 1, 3, 3, 7, 7], [1, 1, 1, 1, 1, 3, 3, 3, 3, 9], [1, 1, 1, 1, 1, 1, 3, 5, 5, 7], [1, 1, 1, 1, 1, 1, 5, 5, 5, 5], [1, 1, 1, 1, 1, 3, 3, 3, 5, 7], [1, 1, 1, 1, 1, 3, 3, 5, 5, 5], [1, 1, 1, 1, 3, 3, 3, 3, 3, 7], [1, 1, 1, 1, 3, 3, 3, 3, 5, 5], [1, 1, 1, 3, 3, 3, 3, 3, 3, 5], [1, 1, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 15], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 13], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 7, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 9]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v5 : b5.all (validOddRow 26) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c5 : b5.map signature = [120000000000000014000000000074648, 120000000000000014640000000086136, 120000000000000015120000000096600, 120000000000000015440000000071000, 120000000000000015920000000078392, 120000000000000016240000000060472, 120000000000000016560000000083736, 120000000000000017200000000086520, 120000000000000017360000000070136, 120000000000000018000000000072920, 120000000000000018160000000059608, 120000000000000018800000000061880, 120000000000000019600000000052888, 120000000000000020400000000045432, 220000000000000009900000000012540, 220000000000000012300000000023340, 220000000000000013900000000036940, 220000000000000014700000000035220, 220000000000000014700000000045660, 220000000000000016140000000049260] := by cbv
theorem len5 : b5.length=20 := by rfl
def b6 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 7, 7], [1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 5, 7], [1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 5, 7], [1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 5, 5], [1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 7], [1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 5, 5], [1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 5], [1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 13], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 7, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 5, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 5, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 5], [1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v6 : b6.all (validOddRow 26) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c6 : b6.map signature = [220000000000000016620000000055092, 220000000000000016940000000042932, 220000000000000017260000000061948, 220000000000000018060000000051780, 220000000000000018700000000055308, 220000000000000018860000000044300, 220000000000000019500000000046932, 220000000000000020300000000040220, 220000000000000021100000000034660, 364000000000000013000000000013468, 364000000000000015400000000021868, 364000000000000016840000000031516, 364000000000000017320000000035500, 364000000000000017640000000029100, 364000000000000018760000000036556, 364000000000000019400000000040540, 364000000000000019560000000031836, 364000000000000020200000000034540, 364000000000000021000000000029820, 364000000000000021800000000025868] := by cbv
theorem len6 : b6.length=20 := by rfl
def b7 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 7]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v7 : b7.all (validOddRow 26) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c7 : b7.map signature = [560000000000000016100000000013160, 560000000000000018340000000018760, 560000000000000019460000000024248, 560000000000000020260000000022000, 560000000000000020900000000024488, 560000000000000021700000000021472, 560000000000000022500000000018840, 816000000000000019040000000011696, 816000000000000020960000000014576] := by cbv
theorem len7 : b7.length=9 := by rfl
def rows : List (List ℕ) := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem cert : lowerCheck 26 rows=true := by
  simp only [lowerCheck,Bool.and_eq_true,rows,List.all_append,List.map_append,v0,v1,v2,v3,v4,v5,v6,v7,c0,c1,c2,c3,c4,c5,c6,c7,Bool.true_and]
  cbv
theorem rlen : rows.length=149 := by simp only [rows,List.length_append,len0,len1,len2,len3,len4,len5,len6,len7] <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s0 : (longSegment 26 0).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s1 : (longSegment 26 1).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s2 : (longSegment 26 2).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s3 : (longSegment 26 3).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s4 : (longSegment 26 4).length=64 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s5 : (longSegment 26 5).length=27 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s6 : (longSegment 26 6).length=4 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s7 : (longSegment 26 7).length=0 := by rw [longSegment_empty 26 7 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s8 : (longSegment 26 8).length=0 := by rw [longSegment_empty 26 8 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s9 : (longSegment 26 9).length=0 := by rw [longSegment_empty 26 9 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s10 : (longSegment 26 10).length=0 := by rw [longSegment_empty 26 10 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s11 : (longSegment 26 11).length=0 := by rw [longSegment_empty 26 11 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s12 : (longSegment 26 12).length=0 := by rw [longSegment_empty 26 12 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s13 : (longSegment 26 13).length=0 := by rw [longSegment_empty 26 13 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s14 : (longSegment 26 14).length=0 := by rw [longSegment_empty 26 14 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s15 : (longSegment 26 15).length=0 := by rw [longSegment_empty 26 15 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s16 : (longSegment 26 16).length=0 := by rw [longSegment_empty 26 16 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s17 : (longSegment 26 17).length=0 := by rw [longSegment_empty 26 17 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s18 : (longSegment 26 18).length=0 := by rw [longSegment_empty 26 18 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s19 : (longSegment 26 19).length=0 := by rw [longSegment_empty 26 19 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s20 : (longSegment 26 20).length=0 := by rw [longSegment_empty 26 20 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s21 : (longSegment 26 21).length=0 := by rw [longSegment_empty 26 21 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s22 : (longSegment 26 22).length=0 := by rw [longSegment_empty 26 22 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s23 : (longSegment 26 23).length=0 := by rw [longSegment_empty 26 23 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s24 : (longSegment 26 24).length=0 := by rw [longSegment_empty 26 24 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s25 : (longSegment 26 25).length=0 := by rw [longSegment_empty 26 25 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s26 : (longSegment 26 26).length=0 := by rw [longSegment_empty 26 26 (by decide)]; rfl
theorem q0 : ((List.range 0).flatMap (longSegment 26)).length=0 := rfl
theorem q1 : ((List.range 1).flatMap (longSegment 26)).length=0 := by
  change ((List.range (0+1)).flatMap (longSegment 26)).length=_
  rw [range_count_succ,q0,s0]
theorem q2 : ((List.range 2).flatMap (longSegment 26)).length=0 := by
  change ((List.range (1+1)).flatMap (longSegment 26)).length=_
  rw [range_count_succ,q1,s1]
theorem q3 : ((List.range 3).flatMap (longSegment 26)).length=0 := by
  change ((List.range (2+1)).flatMap (longSegment 26)).length=_
  rw [range_count_succ,q2,s2]
theorem q4 : ((List.range 4).flatMap (longSegment 26)).length=0 := by
  change ((List.range (3+1)).flatMap (longSegment 26)).length=_
  rw [range_count_succ,q3,s3]
theorem q5 : ((List.range 5).flatMap (longSegment 26)).length=64 := by
  change ((List.range (4+1)).flatMap (longSegment 26)).length=_
  rw [range_count_succ,q4,s4]
theorem q6 : ((List.range 6).flatMap (longSegment 26)).length=91 := by
  change ((List.range (5+1)).flatMap (longSegment 26)).length=_
  rw [range_count_succ,q5,s5]
theorem q7 : ((List.range 7).flatMap (longSegment 26)).length=95 := by
  change ((List.range (6+1)).flatMap (longSegment 26)).length=_
  rw [range_count_succ,q6,s6]
theorem q8 : ((List.range 8).flatMap (longSegment 26)).length=95 := by
  change ((List.range (7+1)).flatMap (longSegment 26)).length=_
  rw [range_count_succ,q7,s7]
theorem q9 : ((List.range 9).flatMap (longSegment 26)).length=95 := by
  change ((List.range (8+1)).flatMap (longSegment 26)).length=_
  rw [range_count_succ,q8,s8]
theorem q10 : ((List.range 10).flatMap (longSegment 26)).length=95 := by
  change ((List.range (9+1)).flatMap (longSegment 26)).length=_
  rw [range_count_succ,q9,s9]
theorem q11 : ((List.range 11).flatMap (longSegment 26)).length=95 := by
  change ((List.range (10+1)).flatMap (longSegment 26)).length=_
  rw [range_count_succ,q10,s10]
theorem q12 : ((List.range 12).flatMap (longSegment 26)).length=95 := by
  change ((List.range (11+1)).flatMap (longSegment 26)).length=_
  rw [range_count_succ,q11,s11]
theorem q13 : ((List.range 13).flatMap (longSegment 26)).length=95 := by
  change ((List.range (12+1)).flatMap (longSegment 26)).length=_
  rw [range_count_succ,q12,s12]
theorem q14 : ((List.range 14).flatMap (longSegment 26)).length=95 := by
  change ((List.range (13+1)).flatMap (longSegment 26)).length=_
  rw [range_count_succ,q13,s13]
theorem q15 : ((List.range 15).flatMap (longSegment 26)).length=95 := by
  change ((List.range (14+1)).flatMap (longSegment 26)).length=_
  rw [range_count_succ,q14,s14]
theorem q16 : ((List.range 16).flatMap (longSegment 26)).length=95 := by
  change ((List.range (15+1)).flatMap (longSegment 26)).length=_
  rw [range_count_succ,q15,s15]
theorem q17 : ((List.range 17).flatMap (longSegment 26)).length=95 := by
  change ((List.range (16+1)).flatMap (longSegment 26)).length=_
  rw [range_count_succ,q16,s16]
theorem q18 : ((List.range 18).flatMap (longSegment 26)).length=95 := by
  change ((List.range (17+1)).flatMap (longSegment 26)).length=_
  rw [range_count_succ,q17,s17]
theorem q19 : ((List.range 19).flatMap (longSegment 26)).length=95 := by
  change ((List.range (18+1)).flatMap (longSegment 26)).length=_
  rw [range_count_succ,q18,s18]
theorem q20 : ((List.range 20).flatMap (longSegment 26)).length=95 := by
  change ((List.range (19+1)).flatMap (longSegment 26)).length=_
  rw [range_count_succ,q19,s19]
theorem q21 : ((List.range 21).flatMap (longSegment 26)).length=95 := by
  change ((List.range (20+1)).flatMap (longSegment 26)).length=_
  rw [range_count_succ,q20,s20]
theorem q22 : ((List.range 22).flatMap (longSegment 26)).length=95 := by
  change ((List.range (21+1)).flatMap (longSegment 26)).length=_
  rw [range_count_succ,q21,s21]
theorem q23 : ((List.range 23).flatMap (longSegment 26)).length=95 := by
  change ((List.range (22+1)).flatMap (longSegment 26)).length=_
  rw [range_count_succ,q22,s22]
theorem q24 : ((List.range 24).flatMap (longSegment 26)).length=95 := by
  change ((List.range (23+1)).flatMap (longSegment 26)).length=_
  rw [range_count_succ,q23,s23]
theorem q25 : ((List.range 25).flatMap (longSegment 26)).length=95 := by
  change ((List.range (24+1)).flatMap (longSegment 26)).length=_
  rw [range_count_succ,q24,s24]
theorem q26 : ((List.range 26).flatMap (longSegment 26)).length=95 := by
  change ((List.range (25+1)).flatMap (longSegment 26)).length=_
  rw [range_count_succ,q25,s25]
theorem q27 : ((List.range 27).flatMap (longSegment 26)).length=95 := by
  change ((List.range (26+1)).flatMap (longSegment 26)).length=_
  rw [range_count_succ,q26,s26]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem single : (singletonProducts 26).length=53 := by
  unfold singletonProducts codes
  rw [show (tuples (fun _ => True) 0 3 26 1).map List.prod = [24, 46, 66, 84, 100, 114, 126, 136, 144, 150, 154, 156, 88, 126, 160, 190, 216, 238, 256, 270, 280, 286, 288, 180, 228, 270, 306, 336, 360, 378, 390, 396, 288, 340, 384, 420, 448, 468, 480, 484, 400, 450, 490, 520, 540, 550, 504, 546, 576, 594, 600, 588, 616, 630, 640, 648] from by cbv]
  have hsort : ([24, 46, 66, 84, 100, 114, 126, 136, 144, 150, 154, 156, 88, 126, 160, 190, 216, 238, 256, 270, 280, 286, 288, 180, 228, 270, 306, 336, 360, 378, 390, 396, 288, 340, 384, 420, 448, 468, 480, 484, 400, 450, 490, 520, 540, 550, 504, 546, 576, 594, 600, 588, 616, 630, 640, 648] : List ℕ).mergeSort (·≤·) = [24, 46, 66, 84, 88, 100, 114, 126, 126, 136, 144, 150, 154, 156, 160, 180, 190, 216, 228, 238, 256, 270, 270, 280, 286, 288, 288, 306, 336, 340, 360, 378, 384, 390, 396, 400, 420, 448, 450, 468, 480, 484, 490, 504, 520, 540, 546, 550, 576, 588, 594, 600, 616, 630, 640, 648] := by
    apply List.Perm.eq_of_pairwise (fun a b _ _ h1 h2=>Nat.le_antisymm h1 h2)
    · exact List.sortedLE_mergeSort.pairwise
    · decide
    · exact (List.mergeSort_perm _ _).trans (by decide)
  rw [hsort]
  cbv
theorem up : 1+(longStrict 26).length+(singletonProducts 26).length≤rows.length := by rw [longStrict_length,q27,single,rlen]
theorem result : Arxiv.«2408.13346».distinctCount 3 26 ≤ Arxiv.«2408.13346».oddCount 3 26 := fastSmall_sound 26 rows cert up
#print axioms result
end Block26
