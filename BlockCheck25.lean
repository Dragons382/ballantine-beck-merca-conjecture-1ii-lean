module

public import BlockTools

/-! # BlockCheck25: proof of Ballantine–Beck–Merca Conjecture 1(ii). -/

@[expose] public section
open TripleFinite
namespace Block25
def b0 : List (List ℕ) := [[25], [1, 1, 23], [1, 3, 21], [1, 5, 19], [1, 7, 17], [1, 9, 15], [1, 11, 13], [3, 3, 19], [3, 5, 17], [3, 7, 15], [3, 9, 13], [3, 11, 11], [5, 5, 15], [5, 7, 13], [5, 9, 11], [7, 7, 11], [7, 9, 9], [1, 1, 1, 1, 21], [1, 1, 1, 3, 19], [1, 1, 1, 5, 17]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v0 : b0.all (validOddRow 25) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c0 : b0.map signature = [0, 1000000000000000230000000000529, 1000000000000000630000000003969, 1000000000000000950000000009025, 1000000000000001190000000014161, 1000000000000001350000000018225, 1000000000000001430000000020449, 1000000000000001710000000029241, 1000000000000002550000000065025, 1000000000000003150000000099225, 1000000000000003510000000123201, 1000000000000003630000000131769, 1000000000000003750000000140625, 1000000000000004550000000207025, 1000000000000004950000000245025, 1000000000000005390000000290521, 1000000000000005670000000321489, 10000000000000001300000000002650, 10000000000000002380000000010858, 10000000000000003220000000022618] := by cbv
theorem len0 : b0.length=20 := by rfl
def b1 : List (List ℕ) := [[1, 1, 1, 7, 15], [1, 1, 3, 3, 17], [1, 1, 1, 9, 13], [1, 1, 1, 11, 11], [1, 1, 3, 5, 15], [1, 3, 3, 3, 15], [1, 1, 3, 7, 13], [1, 1, 3, 9, 11], [1, 1, 5, 5, 13], [1, 3, 3, 5, 13], [1, 1, 5, 7, 11], [1, 1, 5, 9, 9], [3, 3, 3, 3, 13], [1, 1, 7, 7, 9], [1, 3, 3, 7, 11], [1, 3, 3, 9, 9], [1, 3, 5, 5, 11], [1, 3, 5, 7, 9], [3, 3, 3, 5, 11], [1, 3, 7, 7, 7]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v1 : b1.all (validOddRow 25) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c1 : b1.map signature = [10000000000000003820000000033898, 10000000000000003980000000034282, 10000000000000004180000000041818, 10000000000000004300000000044650, 10000000000000005180000000066634, 10000000000000005940000000061722, 10000000000000005980000000095242, 10000000000000006380000000111658, 10000000000000006580000000123994, 10000000000000007340000000099562, 10000000000000007420000000168778, 10000000000000007700000000185434, 10000000000000008100000000085050, 10000000000000008140000000215338, 10000000000000008180000000129562, 10000000000000008460000000140778, 10000000000000008780000000143914, 10000000000000009500000000172810, 10000000000000009540000000117882, 10000000000000009940000000191002] := by cbv
theorem len1 : b1.length=20 := by rfl
def b2 : List (List ℕ) := [[1, 5, 5, 5, 9], [3, 3, 3, 7, 9], [1, 5, 5, 7, 7], [3, 3, 5, 5, 9], [3, 3, 5, 7, 7], [3, 5, 5, 5, 7], [5, 5, 5, 5, 5], [1, 1, 1, 1, 1, 1, 19], [1, 1, 1, 1, 1, 3, 17], [1, 1, 1, 1, 1, 5, 15], [1, 1, 1, 1, 3, 3, 15], [1, 1, 1, 1, 1, 7, 13], [1, 1, 1, 1, 1, 9, 11], [1, 1, 1, 1, 3, 5, 13], [1, 1, 1, 3, 3, 3, 13], [1, 1, 1, 1, 3, 7, 11], [1, 1, 1, 1, 3, 9, 9], [1, 1, 1, 1, 5, 5, 11], [1, 1, 1, 1, 5, 7, 9], [1, 1, 1, 3, 3, 5, 11]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v2 : b2.all (validOddRow 25) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c2 : b2.map signature = [10000000000000010100000000175450, 10000000000000010260000000139482, 10000000000000010540000000189226, 10000000000000010860000000145386, 10000000000000011300000000157306, 10000000000000011900000000157450, 10000000000000012500000000156250, 35000000000000003050000000005435, 35000000000000004650000000015995, 35000000000000005850000000030635, 35000000000000006610000000036211, 35000000000000006650000000043595, 35000000000000007050000000051035, 35000000000000008010000000063131, 35000000000000008770000000056803, 35000000000000008850000000084275, 35000000000000009130000000092155, 35000000000000009450000000103355, 35000000000000010170000000129035, 35000000000000010210000000083971] := by cbv
theorem len2 : b2.length=20 := by rfl
def b3 : List (List ℕ) := [[1, 1, 1, 1, 7, 7, 7], [1, 1, 1, 3, 3, 7, 9], [1, 1, 3, 3, 3, 3, 11], [1, 1, 1, 3, 5, 5, 9], [1, 1, 1, 3, 5, 7, 7], [1, 1, 3, 3, 3, 5, 9], [1, 1, 1, 5, 5, 5, 7], [1, 1, 3, 3, 3, 7, 7], [1, 3, 3, 3, 3, 3, 9], [1, 1, 3, 3, 5, 5, 7], [1, 1, 3, 5, 5, 5, 5], [1, 3, 3, 3, 3, 5, 7], [1, 3, 3, 3, 5, 5, 5], [3, 3, 3, 3, 3, 3, 7], [3, 3, 3, 3, 3, 5, 5], [1, 1, 1, 1, 1, 1, 1, 1, 17], [1, 1, 1, 1, 1, 1, 1, 3, 15], [1, 1, 1, 1, 1, 1, 1, 5, 13], [1, 1, 1, 1, 1, 1, 3, 3, 13], [1, 1, 1, 1, 1, 1, 1, 7, 11]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v3 : b3.all (validOddRow 25) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c3 : b3.map signature = [35000000000000010610000000147347, 35000000000000010930000000101587, 35000000000000010970000000071563, 35000000000000011530000000110683, 35000000000000011970000000121955, 35000000000000012290000000091555, 35000000000000012570000000124523, 35000000000000012730000000100075, 35000000000000013050000000077355, 35000000000000013330000000103987, 35000000000000013930000000105659, 35000000000000014090000000087355, 35000000000000014690000000089347, 35000000000000014850000000074115, 35000000000000015450000000075915, 84000000000000005320000000008148, 84000000000000007280000000019124, 84000000000000008680000000033684, 84000000000000009440000000035252, 84000000000000009520000000045108] := by cbv
theorem len3 : b3.length=20 := by rfl
def b4 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 9, 9], [1, 1, 1, 1, 1, 1, 3, 5, 11], [1, 1, 1, 1, 1, 1, 3, 7, 9], [1, 1, 1, 1, 1, 3, 3, 3, 11], [1, 1, 1, 1, 1, 1, 5, 5, 9], [1, 1, 1, 1, 1, 1, 5, 7, 7], [1, 1, 1, 1, 1, 3, 3, 5, 9], [1, 1, 1, 1, 1, 3, 3, 7, 7], [1, 1, 1, 1, 3, 3, 3, 3, 9], [1, 1, 1, 1, 1, 3, 5, 5, 7], [1, 1, 1, 1, 1, 5, 5, 5, 5], [1, 1, 1, 1, 3, 3, 3, 5, 7], [1, 1, 1, 1, 3, 3, 5, 5, 5], [1, 1, 1, 3, 3, 3, 3, 3, 7], [1, 1, 1, 3, 3, 3, 3, 5, 5], [1, 1, 3, 3, 3, 3, 3, 3, 5], [1, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 15], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 13], [1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 11]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v4 : b4.all (validOddRow 25) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c4 : b4.map signature = [84000000000000009800000000049364, 84000000000000010880000000055604, 84000000000000011600000000068660, 84000000000000011640000000049172, 84000000000000012200000000080660, 84000000000000012640000000090996, 84000000000000012960000000066356, 84000000000000013400000000073556, 84000000000000013720000000056596, 84000000000000014000000000079220, 84000000000000014600000000082260, 84000000000000014760000000066260, 84000000000000015360000000069236, 84000000000000015520000000056308, 84000000000000016120000000058708, 84000000000000016880000000050164, 84000000000000017640000000043092, 165000000000000007950000000010245, 165000000000000010110000000020181, 165000000000000011550000000032565] := by cbv
theorem len4 : b4.length=20 := by rfl
def b5 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 1, 1, 7, 9], [1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 11], [1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 9], [1, 1, 1, 1, 1, 1, 1, 1, 3, 7, 7], [1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 9], [1, 1, 1, 1, 1, 1, 1, 1, 5, 5, 7], [1, 1, 1, 1, 1, 1, 1, 3, 3, 5, 7], [1, 1, 1, 1, 1, 1, 1, 3, 5, 5, 5], [1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 7], [1, 1, 1, 1, 1, 1, 3, 3, 3, 5, 5], [1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 5], [1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 13], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 7, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 5, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 7]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v5 : b5.all (validOddRow 25) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c5 : b5.map signature = [165000000000000012270000000040485, 165000000000000012310000000031821, 165000000000000013630000000045333, 165000000000000014070000000050925, 165000000000000014390000000039725, 165000000000000014670000000058053, 165000000000000015430000000048477, 165000000000000016030000000052149, 165000000000000016190000000041525, 165000000000000016790000000044237, 165000000000000017550000000037925, 165000000000000018310000000032701, 286000000000000010780000000011374, 286000000000000012980000000019294, 286000000000000014300000000028270, 286000000000000014740000000031966, 286000000000000015060000000026526, 286000000000000016100000000033790, 286000000000000016700000000037870, 286000000000000016860000000029550] := by cbv
theorem len5 : b5.length=20 := by rfl
def b6 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 5, 5], [1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 5], [1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 5]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v6 : b6.all (validOddRow 25) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c6 : b6.map signature = [286000000000000017460000000032286, 286000000000000018220000000027918, 286000000000000018980000000024254, 455000000000000013650000000011375, 455000000000000015730000000016783, 455000000000000016770000000021983, 455000000000000017530000000020167, 455000000000000018130000000022639, 455000000000000018890000000019927] := by cbv
theorem len6 : b6.length=9 := by rfl
def rows : List (List ℕ) := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem cert : lowerCheck 25 rows=true := by
  simp only [lowerCheck,Bool.and_eq_true,rows,List.all_append,List.map_append,v0,v1,v2,v3,v4,v5,v6,c0,c1,c2,c3,c4,c5,c6,Bool.true_and]
  cbv
theorem rlen : rows.length=129 := by simp only [rows,List.length_append,len0,len1,len2,len3,len4,len5,len6] <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s0 : (longSegment 25 0).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s1 : (longSegment 25 1).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s2 : (longSegment 25 2).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s3 : (longSegment 25 3).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s4 : (longSegment 25 4).length=54 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s5 : (longSegment 25 5).length=22 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s6 : (longSegment 25 6).length=1 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s7 : (longSegment 25 7).length=0 := by rw [longSegment_empty 25 7 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s8 : (longSegment 25 8).length=0 := by rw [longSegment_empty 25 8 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s9 : (longSegment 25 9).length=0 := by rw [longSegment_empty 25 9 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s10 : (longSegment 25 10).length=0 := by rw [longSegment_empty 25 10 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s11 : (longSegment 25 11).length=0 := by rw [longSegment_empty 25 11 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s12 : (longSegment 25 12).length=0 := by rw [longSegment_empty 25 12 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s13 : (longSegment 25 13).length=0 := by rw [longSegment_empty 25 13 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s14 : (longSegment 25 14).length=0 := by rw [longSegment_empty 25 14 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s15 : (longSegment 25 15).length=0 := by rw [longSegment_empty 25 15 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s16 : (longSegment 25 16).length=0 := by rw [longSegment_empty 25 16 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s17 : (longSegment 25 17).length=0 := by rw [longSegment_empty 25 17 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s18 : (longSegment 25 18).length=0 := by rw [longSegment_empty 25 18 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s19 : (longSegment 25 19).length=0 := by rw [longSegment_empty 25 19 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s20 : (longSegment 25 20).length=0 := by rw [longSegment_empty 25 20 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s21 : (longSegment 25 21).length=0 := by rw [longSegment_empty 25 21 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s22 : (longSegment 25 22).length=0 := by rw [longSegment_empty 25 22 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s23 : (longSegment 25 23).length=0 := by rw [longSegment_empty 25 23 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s24 : (longSegment 25 24).length=0 := by rw [longSegment_empty 25 24 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s25 : (longSegment 25 25).length=0 := by rw [longSegment_empty 25 25 (by decide)]; rfl
theorem q0 : ((List.range 0).flatMap (longSegment 25)).length=0 := rfl
theorem q1 : ((List.range 1).flatMap (longSegment 25)).length=0 := by
  change ((List.range (0+1)).flatMap (longSegment 25)).length=_
  rw [range_count_succ,q0,s0]
theorem q2 : ((List.range 2).flatMap (longSegment 25)).length=0 := by
  change ((List.range (1+1)).flatMap (longSegment 25)).length=_
  rw [range_count_succ,q1,s1]
theorem q3 : ((List.range 3).flatMap (longSegment 25)).length=0 := by
  change ((List.range (2+1)).flatMap (longSegment 25)).length=_
  rw [range_count_succ,q2,s2]
theorem q4 : ((List.range 4).flatMap (longSegment 25)).length=0 := by
  change ((List.range (3+1)).flatMap (longSegment 25)).length=_
  rw [range_count_succ,q3,s3]
theorem q5 : ((List.range 5).flatMap (longSegment 25)).length=54 := by
  change ((List.range (4+1)).flatMap (longSegment 25)).length=_
  rw [range_count_succ,q4,s4]
theorem q6 : ((List.range 6).flatMap (longSegment 25)).length=76 := by
  change ((List.range (5+1)).flatMap (longSegment 25)).length=_
  rw [range_count_succ,q5,s5]
theorem q7 : ((List.range 7).flatMap (longSegment 25)).length=77 := by
  change ((List.range (6+1)).flatMap (longSegment 25)).length=_
  rw [range_count_succ,q6,s6]
theorem q8 : ((List.range 8).flatMap (longSegment 25)).length=77 := by
  change ((List.range (7+1)).flatMap (longSegment 25)).length=_
  rw [range_count_succ,q7,s7]
theorem q9 : ((List.range 9).flatMap (longSegment 25)).length=77 := by
  change ((List.range (8+1)).flatMap (longSegment 25)).length=_
  rw [range_count_succ,q8,s8]
theorem q10 : ((List.range 10).flatMap (longSegment 25)).length=77 := by
  change ((List.range (9+1)).flatMap (longSegment 25)).length=_
  rw [range_count_succ,q9,s9]
theorem q11 : ((List.range 11).flatMap (longSegment 25)).length=77 := by
  change ((List.range (10+1)).flatMap (longSegment 25)).length=_
  rw [range_count_succ,q10,s10]
theorem q12 : ((List.range 12).flatMap (longSegment 25)).length=77 := by
  change ((List.range (11+1)).flatMap (longSegment 25)).length=_
  rw [range_count_succ,q11,s11]
theorem q13 : ((List.range 13).flatMap (longSegment 25)).length=77 := by
  change ((List.range (12+1)).flatMap (longSegment 25)).length=_
  rw [range_count_succ,q12,s12]
theorem q14 : ((List.range 14).flatMap (longSegment 25)).length=77 := by
  change ((List.range (13+1)).flatMap (longSegment 25)).length=_
  rw [range_count_succ,q13,s13]
theorem q15 : ((List.range 15).flatMap (longSegment 25)).length=77 := by
  change ((List.range (14+1)).flatMap (longSegment 25)).length=_
  rw [range_count_succ,q14,s14]
theorem q16 : ((List.range 16).flatMap (longSegment 25)).length=77 := by
  change ((List.range (15+1)).flatMap (longSegment 25)).length=_
  rw [range_count_succ,q15,s15]
theorem q17 : ((List.range 17).flatMap (longSegment 25)).length=77 := by
  change ((List.range (16+1)).flatMap (longSegment 25)).length=_
  rw [range_count_succ,q16,s16]
theorem q18 : ((List.range 18).flatMap (longSegment 25)).length=77 := by
  change ((List.range (17+1)).flatMap (longSegment 25)).length=_
  rw [range_count_succ,q17,s17]
theorem q19 : ((List.range 19).flatMap (longSegment 25)).length=77 := by
  change ((List.range (18+1)).flatMap (longSegment 25)).length=_
  rw [range_count_succ,q18,s18]
theorem q20 : ((List.range 20).flatMap (longSegment 25)).length=77 := by
  change ((List.range (19+1)).flatMap (longSegment 25)).length=_
  rw [range_count_succ,q19,s19]
theorem q21 : ((List.range 21).flatMap (longSegment 25)).length=77 := by
  change ((List.range (20+1)).flatMap (longSegment 25)).length=_
  rw [range_count_succ,q20,s20]
theorem q22 : ((List.range 22).flatMap (longSegment 25)).length=77 := by
  change ((List.range (21+1)).flatMap (longSegment 25)).length=_
  rw [range_count_succ,q21,s21]
theorem q23 : ((List.range 23).flatMap (longSegment 25)).length=77 := by
  change ((List.range (22+1)).flatMap (longSegment 25)).length=_
  rw [range_count_succ,q22,s22]
theorem q24 : ((List.range 24).flatMap (longSegment 25)).length=77 := by
  change ((List.range (23+1)).flatMap (longSegment 25)).length=_
  rw [range_count_succ,q23,s23]
theorem q25 : ((List.range 25).flatMap (longSegment 25)).length=77 := by
  change ((List.range (24+1)).flatMap (longSegment 25)).length=_
  rw [range_count_succ,q24,s24]
theorem q26 : ((List.range 26).flatMap (longSegment 25)).length=77 := by
  change ((List.range (25+1)).flatMap (longSegment 25)).length=_
  rw [range_count_succ,q25,s25]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem single : (singletonProducts 25).length=51 := by
  unfold singletonProducts codes
  rw [show (tuples (fun _ => True) 0 3 25 1).map List.prod = [23, 44, 63, 80, 95, 108, 119, 128, 135, 140, 143, 144, 84, 120, 152, 180, 204, 224, 240, 252, 260, 264, 171, 216, 255, 288, 315, 336, 351, 360, 363, 272, 320, 360, 392, 416, 432, 440, 375, 420, 455, 480, 495, 500, 468, 504, 528, 540, 539, 560, 567, 576] from by cbv]
  have hsort : ([23, 44, 63, 80, 95, 108, 119, 128, 135, 140, 143, 144, 84, 120, 152, 180, 204, 224, 240, 252, 260, 264, 171, 216, 255, 288, 315, 336, 351, 360, 363, 272, 320, 360, 392, 416, 432, 440, 375, 420, 455, 480, 495, 500, 468, 504, 528, 540, 539, 560, 567, 576] : List ℕ).mergeSort (·≤·) = [23, 44, 63, 80, 84, 95, 108, 119, 120, 128, 135, 140, 143, 144, 152, 171, 180, 204, 216, 224, 240, 252, 255, 260, 264, 272, 288, 315, 320, 336, 351, 360, 360, 363, 375, 392, 416, 420, 432, 440, 455, 468, 480, 495, 500, 504, 528, 539, 540, 560, 567, 576] := by
    apply List.Perm.eq_of_pairwise (fun a b _ _ h1 h2=>Nat.le_antisymm h1 h2)
    · exact List.sortedLE_mergeSort.pairwise
    · decide
    · exact (List.mergeSort_perm _ _).trans (by decide)
  rw [hsort]
  cbv
theorem up : 1+(longStrict 25).length+(singletonProducts 25).length≤rows.length := by rw [longStrict_length,q26,single,rlen]
theorem result : Arxiv.«2408.13346».distinctCount 3 25 ≤ Arxiv.«2408.13346».oddCount 3 25 := fastSmall_sound 25 rows cert up
#print axioms result
end Block25
