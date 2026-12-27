module

public import BlockTools

/-! # BlockCheck23: proof of Ballantine–Beck–Merca Conjecture 1(ii). -/

@[expose] public section
open TripleFinite
namespace Block23
def b0 : List (List ℕ) := [[23], [1, 1, 21], [1, 3, 19], [1, 5, 17], [1, 7, 15], [1, 9, 13], [1, 11, 11], [3, 3, 17], [3, 5, 15], [3, 7, 13], [3, 9, 11], [5, 5, 13], [5, 7, 11], [5, 9, 9], [7, 7, 9], [1, 1, 1, 1, 19], [1, 1, 1, 3, 17], [1, 1, 1, 5, 15], [1, 1, 1, 7, 13], [1, 1, 3, 3, 15]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v0 : b0.all (validOddRow 23) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c0 : b0.map signature = [0, 1000000000000000210000000000441, 1000000000000000570000000003249, 1000000000000000850000000007225, 1000000000000001050000000011025, 1000000000000001170000000013689, 1000000000000001210000000014641, 1000000000000001530000000023409, 1000000000000002250000000050625, 1000000000000002730000000074529, 1000000000000002970000000088209, 1000000000000003250000000105625, 1000000000000003850000000148225, 1000000000000004050000000164025, 1000000000000004410000000194481, 10000000000000001180000000002170, 10000000000000002140000000008698, 10000000000000002860000000017626, 10000000000000003340000000025498, 10000000000000003540000000026730] := by cbv
theorem len0 : b0.length=20 := by rfl
def b1 : List (List ℕ) := [[1, 1, 1, 9, 11], [1, 1, 3, 5, 13], [1, 1, 3, 7, 11], [1, 3, 3, 3, 13], [1, 1, 3, 9, 9], [1, 1, 5, 5, 11], [1, 1, 5, 7, 9], [1, 3, 3, 5, 11], [1, 1, 7, 7, 7], [1, 3, 3, 7, 9], [3, 3, 3, 3, 11], [1, 3, 5, 5, 9], [1, 3, 5, 7, 7], [3, 3, 3, 5, 9], [1, 5, 5, 5, 7], [3, 3, 3, 7, 7], [3, 3, 5, 5, 7], [3, 5, 5, 5, 5], [1, 1, 1, 1, 1, 1, 17], [1, 1, 1, 1, 1, 3, 15]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v1 : b1.all (validOddRow 23) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c1 : b1.map signature = [10000000000000003580000000030010, 10000000000000004540000000050170, 10000000000000005140000000068458, 10000000000000005220000000046602, 10000000000000005340000000075258, 10000000000000005660000000089146, 10000000000000006220000000113818, 10000000000000006340000000072010, 10000000000000006580000000132202, 10000000000000006900000000088362, 10000000000000007020000000061722, 10000000000000007420000000098554, 10000000000000007780000000109642, 10000000000000008100000000081162, 10000000000000008300000000113050, 10000000000000008460000000089370, 10000000000000008980000000093994, 10000000000000009500000000096250, 35000000000000002750000000004355, 35000000000000004150000000012475] := by cbv
theorem len1 : b1.length=20 := by rfl
def b2 : List (List ℕ) := [[1, 1, 1, 1, 1, 5, 13], [1, 1, 1, 1, 1, 7, 11], [1, 1, 1, 1, 3, 3, 13], [1, 1, 1, 1, 1, 9, 9], [1, 1, 1, 1, 3, 5, 11], [1, 1, 1, 1, 3, 7, 9], [1, 1, 1, 3, 3, 3, 11], [1, 1, 1, 1, 5, 5, 9], [1, 1, 1, 1, 5, 7, 7], [1, 1, 1, 3, 3, 5, 9], [1, 1, 1, 3, 3, 7, 7], [1, 1, 3, 3, 3, 3, 9], [1, 1, 1, 3, 5, 5, 7], [1, 1, 1, 5, 5, 5, 5], [1, 1, 3, 3, 3, 5, 7], [1, 1, 3, 3, 5, 5, 5], [1, 3, 3, 3, 3, 3, 7], [1, 3, 3, 3, 3, 5, 5], [3, 3, 3, 3, 3, 3, 5], [1, 1, 1, 1, 1, 1, 1, 1, 15]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v2 : b2.all (validOddRow 23) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c2 : b2.map signature = [35000000000000005150000000023075, 35000000000000005750000000031355, 35000000000000005830000000027307, 35000000000000005950000000034435, 35000000000000006950000000045515, 35000000000000007510000000057115, 35000000000000007630000000041107, 35000000000000008030000000070115, 35000000000000008390000000080171, 35000000000000008710000000057451, 35000000000000009070000000064243, 35000000000000009390000000049203, 35000000000000009590000000070523, 35000000000000010110000000074051, 35000000000000010270000000058819, 35000000000000010790000000062155, 35000000000000010950000000049995, 35000000000000011470000000052627, 35000000000000012150000000044955, 84000000000000004760000000006356] := by cbv
theorem len2 : b2.length=20 := by rfl
def b3 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 3, 13], [1, 1, 1, 1, 1, 1, 1, 5, 11], [1, 1, 1, 1, 1, 1, 1, 7, 9], [1, 1, 1, 1, 1, 1, 3, 3, 11], [1, 1, 1, 1, 1, 1, 3, 5, 9], [1, 1, 1, 1, 1, 1, 3, 7, 7], [1, 1, 1, 1, 1, 3, 3, 3, 9], [1, 1, 1, 1, 1, 1, 5, 5, 7], [1, 1, 1, 1, 1, 3, 3, 5, 7], [1, 1, 1, 1, 1, 3, 5, 5, 5], [1, 1, 1, 1, 3, 3, 3, 3, 7], [1, 1, 1, 1, 3, 3, 3, 5, 5], [1, 1, 1, 3, 3, 3, 3, 3, 5], [1, 1, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 13], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 7, 7], [1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 9], [1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 7]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v3 : b3.all (validOddRow 23) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c3 : b3.map signature = [84000000000000006440000000014420, 84000000000000007560000000024276, 84000000000000008120000000030548, 84000000000000008240000000025460, 84000000000000009320000000037844, 84000000000000009680000000042932, 84000000000000010000000000033652, 84000000000000010200000000050580, 84000000000000010880000000042164, 84000000000000011400000000046100, 84000000000000011560000000036244, 84000000000000012080000000039092, 84000000000000012760000000033556, 84000000000000013440000000028980, 165000000000000007050000000007725, 165000000000000008850000000014565, 165000000000000009930000000022125, 165000000000000010290000000025221, 165000000000000010610000000021701, 165000000000000011490000000028533] := by cbv
theorem len3 : b3.length=20 := by rfl
def b4 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 1, 5, 5, 5], [1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 7], [1, 1, 1, 1, 1, 1, 1, 3, 3, 5, 5], [1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 5], [1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 5], [1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v4 : b4.all (validOddRow 23) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c4 : b4.map signature = [165000000000000012010000000032781, 165000000000000012170000000025229, 165000000000000012690000000028005, 165000000000000013370000000024317, 165000000000000014050000000021205, 286000000000000009460000000008206, 286000000000000011220000000013134, 286000000000000012100000000017710, 286000000000000012780000000016734, 286000000000000013300000000019150, 286000000000000013980000000017022, 286000000000000014660000000015086, 455000000000000011830000000007735, 455000000000000013390000000010543, 455000000000000013910000000012311, 455000000000000014590000000011455, 455000000000000015270000000010407, 680000000000000014000000000006440, 680000000000000015200000000007400] := by cbv
theorem len4 : b4.length=19 := by rfl
def rows : List (List ℕ) := b0 ++ b1 ++ b2 ++ b3 ++ b4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem cert : lowerCheck 23 rows=true := by
  simp only [lowerCheck,Bool.and_eq_true,rows,List.all_append,List.map_append,v0,v1,v2,v3,v4,c0,c1,c2,c3,c4,Bool.true_and]
  cbv
theorem rlen : rows.length=99 := by simp only [rows,List.length_append,len0,len1,len2,len3,len4] <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s0 : (longSegment 23 0).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s1 : (longSegment 23 1).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s2 : (longSegment 23 2).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s3 : (longSegment 23 3).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s4 : (longSegment 23 4).length=39 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s5 : (longSegment 23 5).length=16 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s6 : (longSegment 23 6).length=0 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s7 : (longSegment 23 7).length=0 := by rw [longSegment_empty 23 7 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s8 : (longSegment 23 8).length=0 := by rw [longSegment_empty 23 8 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s9 : (longSegment 23 9).length=0 := by rw [longSegment_empty 23 9 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s10 : (longSegment 23 10).length=0 := by rw [longSegment_empty 23 10 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s11 : (longSegment 23 11).length=0 := by rw [longSegment_empty 23 11 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s12 : (longSegment 23 12).length=0 := by rw [longSegment_empty 23 12 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s13 : (longSegment 23 13).length=0 := by rw [longSegment_empty 23 13 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s14 : (longSegment 23 14).length=0 := by rw [longSegment_empty 23 14 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s15 : (longSegment 23 15).length=0 := by rw [longSegment_empty 23 15 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s16 : (longSegment 23 16).length=0 := by rw [longSegment_empty 23 16 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s17 : (longSegment 23 17).length=0 := by rw [longSegment_empty 23 17 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s18 : (longSegment 23 18).length=0 := by rw [longSegment_empty 23 18 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s19 : (longSegment 23 19).length=0 := by rw [longSegment_empty 23 19 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s20 : (longSegment 23 20).length=0 := by rw [longSegment_empty 23 20 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s21 : (longSegment 23 21).length=0 := by rw [longSegment_empty 23 21 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s22 : (longSegment 23 22).length=0 := by rw [longSegment_empty 23 22 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s23 : (longSegment 23 23).length=0 := by rw [longSegment_empty 23 23 (by decide)]; rfl
theorem q0 : ((List.range 0).flatMap (longSegment 23)).length=0 := rfl
theorem q1 : ((List.range 1).flatMap (longSegment 23)).length=0 := by
  change ((List.range (0+1)).flatMap (longSegment 23)).length=_
  rw [range_count_succ,q0,s0]
theorem q2 : ((List.range 2).flatMap (longSegment 23)).length=0 := by
  change ((List.range (1+1)).flatMap (longSegment 23)).length=_
  rw [range_count_succ,q1,s1]
theorem q3 : ((List.range 3).flatMap (longSegment 23)).length=0 := by
  change ((List.range (2+1)).flatMap (longSegment 23)).length=_
  rw [range_count_succ,q2,s2]
theorem q4 : ((List.range 4).flatMap (longSegment 23)).length=0 := by
  change ((List.range (3+1)).flatMap (longSegment 23)).length=_
  rw [range_count_succ,q3,s3]
theorem q5 : ((List.range 5).flatMap (longSegment 23)).length=39 := by
  change ((List.range (4+1)).flatMap (longSegment 23)).length=_
  rw [range_count_succ,q4,s4]
theorem q6 : ((List.range 6).flatMap (longSegment 23)).length=55 := by
  change ((List.range (5+1)).flatMap (longSegment 23)).length=_
  rw [range_count_succ,q5,s5]
theorem q7 : ((List.range 7).flatMap (longSegment 23)).length=55 := by
  change ((List.range (6+1)).flatMap (longSegment 23)).length=_
  rw [range_count_succ,q6,s6]
theorem q8 : ((List.range 8).flatMap (longSegment 23)).length=55 := by
  change ((List.range (7+1)).flatMap (longSegment 23)).length=_
  rw [range_count_succ,q7,s7]
theorem q9 : ((List.range 9).flatMap (longSegment 23)).length=55 := by
  change ((List.range (8+1)).flatMap (longSegment 23)).length=_
  rw [range_count_succ,q8,s8]
theorem q10 : ((List.range 10).flatMap (longSegment 23)).length=55 := by
  change ((List.range (9+1)).flatMap (longSegment 23)).length=_
  rw [range_count_succ,q9,s9]
theorem q11 : ((List.range 11).flatMap (longSegment 23)).length=55 := by
  change ((List.range (10+1)).flatMap (longSegment 23)).length=_
  rw [range_count_succ,q10,s10]
theorem q12 : ((List.range 12).flatMap (longSegment 23)).length=55 := by
  change ((List.range (11+1)).flatMap (longSegment 23)).length=_
  rw [range_count_succ,q11,s11]
theorem q13 : ((List.range 13).flatMap (longSegment 23)).length=55 := by
  change ((List.range (12+1)).flatMap (longSegment 23)).length=_
  rw [range_count_succ,q12,s12]
theorem q14 : ((List.range 14).flatMap (longSegment 23)).length=55 := by
  change ((List.range (13+1)).flatMap (longSegment 23)).length=_
  rw [range_count_succ,q13,s13]
theorem q15 : ((List.range 15).flatMap (longSegment 23)).length=55 := by
  change ((List.range (14+1)).flatMap (longSegment 23)).length=_
  rw [range_count_succ,q14,s14]
theorem q16 : ((List.range 16).flatMap (longSegment 23)).length=55 := by
  change ((List.range (15+1)).flatMap (longSegment 23)).length=_
  rw [range_count_succ,q15,s15]
theorem q17 : ((List.range 17).flatMap (longSegment 23)).length=55 := by
  change ((List.range (16+1)).flatMap (longSegment 23)).length=_
  rw [range_count_succ,q16,s16]
theorem q18 : ((List.range 18).flatMap (longSegment 23)).length=55 := by
  change ((List.range (17+1)).flatMap (longSegment 23)).length=_
  rw [range_count_succ,q17,s17]
theorem q19 : ((List.range 19).flatMap (longSegment 23)).length=55 := by
  change ((List.range (18+1)).flatMap (longSegment 23)).length=_
  rw [range_count_succ,q18,s18]
theorem q20 : ((List.range 20).flatMap (longSegment 23)).length=55 := by
  change ((List.range (19+1)).flatMap (longSegment 23)).length=_
  rw [range_count_succ,q19,s19]
theorem q21 : ((List.range 21).flatMap (longSegment 23)).length=55 := by
  change ((List.range (20+1)).flatMap (longSegment 23)).length=_
  rw [range_count_succ,q20,s20]
theorem q22 : ((List.range 22).flatMap (longSegment 23)).length=55 := by
  change ((List.range (21+1)).flatMap (longSegment 23)).length=_
  rw [range_count_succ,q21,s21]
theorem q23 : ((List.range 23).flatMap (longSegment 23)).length=55 := by
  change ((List.range (22+1)).flatMap (longSegment 23)).length=_
  rw [range_count_succ,q22,s22]
theorem q24 : ((List.range 24).flatMap (longSegment 23)).length=55 := by
  change ((List.range (23+1)).flatMap (longSegment 23)).length=_
  rw [range_count_succ,q23,s23]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem single : (singletonProducts 23).length=43 := by
  unfold singletonProducts codes
  rw [show (tuples (fun _ => True) 0 3 23 1).map List.prod = [21, 40, 57, 72, 85, 96, 105, 112, 117, 120, 121, 76, 108, 136, 160, 180, 196, 208, 216, 220, 153, 192, 225, 252, 273, 288, 297, 300, 240, 280, 312, 336, 352, 360, 325, 360, 385, 400, 405, 396, 420, 432, 441, 448] from by cbv]
  have hsort : ([21, 40, 57, 72, 85, 96, 105, 112, 117, 120, 121, 76, 108, 136, 160, 180, 196, 208, 216, 220, 153, 192, 225, 252, 273, 288, 297, 300, 240, 280, 312, 336, 352, 360, 325, 360, 385, 400, 405, 396, 420, 432, 441, 448] : List ℕ).mergeSort (·≤·) = [21, 40, 57, 72, 76, 85, 96, 105, 108, 112, 117, 120, 121, 136, 153, 160, 180, 192, 196, 208, 216, 220, 225, 240, 252, 273, 280, 288, 297, 300, 312, 325, 336, 352, 360, 360, 385, 396, 400, 405, 420, 432, 441, 448] := by
    apply List.Perm.eq_of_pairwise (fun a b _ _ h1 h2=>Nat.le_antisymm h1 h2)
    · exact List.sortedLE_mergeSort.pairwise
    · decide
    · exact (List.mergeSort_perm _ _).trans (by decide)
  rw [hsort]
  cbv
theorem up : 1+(longStrict 23).length+(singletonProducts 23).length≤rows.length := by rw [longStrict_length,q24,single,rlen]
theorem result : Arxiv.«2408.13346».distinctCount 3 23 ≤ Arxiv.«2408.13346».oddCount 3 23 := fastSmall_sound 23 rows cert up
#print axioms result
end Block23
