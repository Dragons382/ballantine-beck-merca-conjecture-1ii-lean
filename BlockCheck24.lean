module

public import BlockTools

/-! # BlockCheck24: proof of Ballantine–Beck–Merca Conjecture 1(ii). -/

@[expose] public section
open TripleFinite
namespace Block24
def b0 : List (List ℕ) := [[11, 13], [1, 1, 1, 21], [1, 1, 3, 19], [1, 1, 5, 17], [1, 1, 7, 15], [1, 1, 9, 13], [1, 3, 3, 17], [1, 1, 11, 11], [1, 3, 5, 15], [1, 3, 7, 13], [3, 3, 3, 15], [1, 3, 9, 11], [1, 5, 5, 13], [3, 3, 5, 13], [1, 5, 7, 11], [1, 5, 9, 9], [1, 7, 7, 9], [3, 3, 7, 11], [3, 3, 9, 9], [3, 5, 5, 11]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v0 : b0.all (validOddRow 24) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c0 : b0.map signature = [0, 4000000000000000640000000001324, 4000000000000001360000000006868, 4000000000000001920000000014764, 4000000000000002320000000022324, 4000000000000002560000000027628, 4000000000000002640000000028692, 4000000000000002640000000029524, 4000000000000003600000000058500, 4000000000000004240000000084772, 4000000000000004320000000055404, 4000000000000004560000000099828, 4000000000000004800000000114700, 4000000000000005520000000091764, 4000000000000005520000000158404, 4000000000000005760000000174636, 4000000000000006160000000204820, 4000000000000006240000000120492, 4000000000000006480000000131220, 4000000000000006800000000135700] := by cbv
theorem len0 : b0.length=20 := by rfl
def b1 : List (List ℕ) := [[3, 5, 7, 9], [3, 7, 7, 7], [5, 5, 5, 9], [5, 5, 7, 7], [1, 1, 1, 1, 1, 19], [1, 1, 1, 1, 3, 17], [1, 1, 1, 1, 5, 15], [1, 1, 1, 1, 7, 13], [1, 1, 1, 3, 3, 15], [1, 1, 1, 1, 9, 11], [1, 1, 1, 3, 5, 13], [1, 1, 3, 3, 3, 13], [1, 1, 1, 3, 7, 11], [1, 1, 1, 3, 9, 9], [1, 1, 1, 5, 5, 11], [1, 1, 1, 5, 7, 9], [1, 1, 3, 3, 5, 11], [1, 1, 1, 7, 7, 7], [1, 1, 3, 3, 7, 9], [1, 3, 3, 3, 3, 11]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v1 : b1.all (validOddRow 24) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c1 : b1.map signature = [4000000000000007440000000164196, 4000000000000007840000000182476, 4000000000000008000000000167500, 4000000000000008400000000181300, 20000000000000002000000000003620, 20000000000000003280000000012196, 20000000000000004240000000024004, 20000000000000004880000000034436, 20000000000000004960000000031348, 20000000000000005200000000040420, 20000000000000006160000000056548, 20000000000000006880000000051604, 20000000000000006880000000076276, 20000000000000007120000000083620, 20000000000000007440000000096164, 20000000000000008080000000121348, 20000000000000008160000000077908, 20000000000000008480000000139700, 20000000000000008800000000094900, 20000000000000008880000000066564] := by cbv
theorem len1 : b1.length=20 := by rfl
def b2 : List (List ℕ) := [[1, 1, 3, 5, 5, 9], [1, 1, 3, 5, 7, 7], [1, 3, 3, 3, 5, 9], [1, 1, 5, 5, 5, 7], [1, 3, 3, 3, 7, 7], [3, 3, 3, 3, 3, 9], [1, 3, 3, 5, 5, 7], [1, 3, 5, 5, 5, 5], [3, 3, 3, 3, 5, 7], [3, 3, 3, 5, 5, 5], [1, 1, 1, 1, 1, 1, 1, 17], [1, 1, 1, 1, 1, 1, 3, 15], [1, 1, 1, 1, 1, 1, 5, 13], [1, 1, 1, 1, 1, 3, 3, 13], [1, 1, 1, 1, 1, 1, 7, 11], [1, 1, 1, 1, 1, 1, 9, 9], [1, 1, 1, 1, 1, 3, 5, 11], [1, 1, 1, 1, 1, 3, 7, 9], [1, 1, 1, 1, 3, 3, 3, 11], [1, 1, 1, 1, 1, 5, 5, 9]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v2 : b2.all (validOddRow 24) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c2 : b2.map signature = [20000000000000009360000000104548, 20000000000000009760000000115732, 20000000000000010080000000086292, 20000000000000010320000000118724, 20000000000000010480000000094660, 20000000000000010800000000072900, 20000000000000011040000000098932, 20000000000000011600000000100900, 20000000000000011760000000082980, 20000000000000012320000000085204, 56000000000000003920000000006104, 56000000000000005600000000015680, 56000000000000006800000000028280, 56000000000000007520000000031184, 56000000000000007520000000038144, 56000000000000007760000000041816, 56000000000000008800000000050480, 56000000000000009440000000062816, 56000000000000009520000000045064, 56000000000000010000000000075320] := by cbv
theorem len2 : b2.length=20 := by rfl
def b3 : List (List ℕ) := [[1, 1, 1, 1, 1, 5, 7, 7], [1, 1, 1, 1, 3, 3, 5, 9], [1, 1, 1, 1, 3, 3, 7, 7], [1, 1, 1, 3, 3, 3, 3, 9], [1, 1, 1, 1, 3, 5, 5, 7], [1, 1, 1, 1, 5, 5, 5, 5], [1, 1, 1, 3, 3, 3, 5, 7], [1, 1, 1, 3, 3, 5, 5, 5], [1, 1, 3, 3, 3, 3, 3, 7], [1, 1, 3, 3, 3, 3, 5, 5], [1, 3, 3, 3, 3, 3, 3, 5], [3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 15], [1, 1, 1, 1, 1, 1, 1, 1, 3, 13], [1, 1, 1, 1, 1, 1, 1, 1, 5, 11], [1, 1, 1, 1, 1, 1, 1, 1, 7, 9], [1, 1, 1, 1, 1, 1, 1, 3, 3, 11], [1, 1, 1, 1, 1, 1, 1, 3, 5, 9], [1, 1, 1, 1, 1, 1, 1, 3, 7, 7], [1, 1, 1, 1, 1, 1, 3, 3, 3, 9]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v3 : b3.all (validOddRow 24) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c3 : b3.map signature = [56000000000000010400000000085520, 56000000000000010720000000061840, 56000000000000011120000000068840, 56000000000000011440000000052840, 56000000000000011680000000074816, 56000000000000012240000000078104, 56000000000000012400000000062488, 56000000000000012960000000065648, 56000000000000013120000000053104, 56000000000000013680000000055624, 56000000000000014400000000047520, 56000000000000015120000000040824, 120000000000000006240000000008184, 120000000000000008160000000017208, 120000000000000009440000000028344, 120000000000000010080000000035448, 120000000000000010160000000028568, 120000000000000011360000000041528, 120000000000000011760000000046872, 120000000000000012080000000036632] := by cbv
theorem len3 : b3.length=20 := by rfl
def b4 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 5, 5, 7], [1, 1, 1, 1, 1, 1, 3, 3, 5, 7], [1, 1, 1, 1, 1, 1, 3, 5, 5, 5], [1, 1, 1, 1, 1, 3, 3, 3, 3, 7], [1, 1, 1, 1, 1, 3, 3, 3, 5, 5], [1, 1, 1, 1, 3, 3, 3, 3, 3, 5], [1, 1, 1, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 13], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 7, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 5, 5], [1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 7], [1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 5, 5], [1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 5], [1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 9]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v4 : b4.all (validOddRow 24) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c4 : b4.map signature = [120000000000000012320000000054264, 120000000000000013040000000045272, 120000000000000013600000000049080, 120000000000000013760000000038840, 120000000000000014320000000041624, 120000000000000015040000000035704, 120000000000000015760000000030808, 220000000000000008800000000009460, 220000000000000010800000000016860, 220000000000000012000000000025140, 220000000000000012400000000028540, 220000000000000012720000000024060, 220000000000000013680000000031116, 220000000000000014240000000035284, 220000000000000014400000000027348, 220000000000000014960000000030108, 220000000000000015680000000026084, 220000000000000016400000000022700, 364000000000000011440000000009724, 364000000000000013360000000014908] := by cbv
theorem len4 : b4.length=20 := by rfl
def b5 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v5 : b5.all (validOddRow 24) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c5 : b5.map signature = [364000000000000014320000000019804, 364000000000000015040000000018412, 364000000000000015600000000020860, 364000000000000016320000000018444, 364000000000000017040000000016284, 560000000000000014000000000008960, 560000000000000015680000000011816, 560000000000000016240000000013664, 560000000000000016960000000012568, 560000000000000017680000000011344, 816000000000000016320000000007344, 816000000000000017600000000008240, 816000000000000018320000000007664, 1140000000000000018240000000005244] := by cbv
theorem len5 : b5.length=14 := by rfl
def rows : List (List ℕ) := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem cert : lowerCheck 24 rows=true := by
  simp only [lowerCheck,Bool.and_eq_true,rows,List.all_append,List.map_append,v0,v1,v2,v3,v4,v5,c0,c1,c2,c3,c4,c5,Bool.true_and]
  cbv
theorem rlen : rows.length=114 := by simp only [rows,List.length_append,len0,len1,len2,len3,len4,len5] <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s0 : (longSegment 24 0).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s1 : (longSegment 24 1).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s2 : (longSegment 24 2).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s3 : (longSegment 24 3).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s4 : (longSegment 24 4).length=47 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s5 : (longSegment 24 5).length=18 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s6 : (longSegment 24 6).length=1 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s7 : (longSegment 24 7).length=0 := by rw [longSegment_empty 24 7 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s8 : (longSegment 24 8).length=0 := by rw [longSegment_empty 24 8 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s9 : (longSegment 24 9).length=0 := by rw [longSegment_empty 24 9 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s10 : (longSegment 24 10).length=0 := by rw [longSegment_empty 24 10 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s11 : (longSegment 24 11).length=0 := by rw [longSegment_empty 24 11 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s12 : (longSegment 24 12).length=0 := by rw [longSegment_empty 24 12 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s13 : (longSegment 24 13).length=0 := by rw [longSegment_empty 24 13 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s14 : (longSegment 24 14).length=0 := by rw [longSegment_empty 24 14 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s15 : (longSegment 24 15).length=0 := by rw [longSegment_empty 24 15 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s16 : (longSegment 24 16).length=0 := by rw [longSegment_empty 24 16 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s17 : (longSegment 24 17).length=0 := by rw [longSegment_empty 24 17 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s18 : (longSegment 24 18).length=0 := by rw [longSegment_empty 24 18 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s19 : (longSegment 24 19).length=0 := by rw [longSegment_empty 24 19 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s20 : (longSegment 24 20).length=0 := by rw [longSegment_empty 24 20 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s21 : (longSegment 24 21).length=0 := by rw [longSegment_empty 24 21 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s22 : (longSegment 24 22).length=0 := by rw [longSegment_empty 24 22 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s23 : (longSegment 24 23).length=0 := by rw [longSegment_empty 24 23 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s24 : (longSegment 24 24).length=0 := by rw [longSegment_empty 24 24 (by decide)]; rfl
theorem q0 : ((List.range 0).flatMap (longSegment 24)).length=0 := rfl
theorem q1 : ((List.range 1).flatMap (longSegment 24)).length=0 := by
  change ((List.range (0+1)).flatMap (longSegment 24)).length=_
  rw [range_count_succ,q0,s0]
theorem q2 : ((List.range 2).flatMap (longSegment 24)).length=0 := by
  change ((List.range (1+1)).flatMap (longSegment 24)).length=_
  rw [range_count_succ,q1,s1]
theorem q3 : ((List.range 3).flatMap (longSegment 24)).length=0 := by
  change ((List.range (2+1)).flatMap (longSegment 24)).length=_
  rw [range_count_succ,q2,s2]
theorem q4 : ((List.range 4).flatMap (longSegment 24)).length=0 := by
  change ((List.range (3+1)).flatMap (longSegment 24)).length=_
  rw [range_count_succ,q3,s3]
theorem q5 : ((List.range 5).flatMap (longSegment 24)).length=47 := by
  change ((List.range (4+1)).flatMap (longSegment 24)).length=_
  rw [range_count_succ,q4,s4]
theorem q6 : ((List.range 6).flatMap (longSegment 24)).length=65 := by
  change ((List.range (5+1)).flatMap (longSegment 24)).length=_
  rw [range_count_succ,q5,s5]
theorem q7 : ((List.range 7).flatMap (longSegment 24)).length=66 := by
  change ((List.range (6+1)).flatMap (longSegment 24)).length=_
  rw [range_count_succ,q6,s6]
theorem q8 : ((List.range 8).flatMap (longSegment 24)).length=66 := by
  change ((List.range (7+1)).flatMap (longSegment 24)).length=_
  rw [range_count_succ,q7,s7]
theorem q9 : ((List.range 9).flatMap (longSegment 24)).length=66 := by
  change ((List.range (8+1)).flatMap (longSegment 24)).length=_
  rw [range_count_succ,q8,s8]
theorem q10 : ((List.range 10).flatMap (longSegment 24)).length=66 := by
  change ((List.range (9+1)).flatMap (longSegment 24)).length=_
  rw [range_count_succ,q9,s9]
theorem q11 : ((List.range 11).flatMap (longSegment 24)).length=66 := by
  change ((List.range (10+1)).flatMap (longSegment 24)).length=_
  rw [range_count_succ,q10,s10]
theorem q12 : ((List.range 12).flatMap (longSegment 24)).length=66 := by
  change ((List.range (11+1)).flatMap (longSegment 24)).length=_
  rw [range_count_succ,q11,s11]
theorem q13 : ((List.range 13).flatMap (longSegment 24)).length=66 := by
  change ((List.range (12+1)).flatMap (longSegment 24)).length=_
  rw [range_count_succ,q12,s12]
theorem q14 : ((List.range 14).flatMap (longSegment 24)).length=66 := by
  change ((List.range (13+1)).flatMap (longSegment 24)).length=_
  rw [range_count_succ,q13,s13]
theorem q15 : ((List.range 15).flatMap (longSegment 24)).length=66 := by
  change ((List.range (14+1)).flatMap (longSegment 24)).length=_
  rw [range_count_succ,q14,s14]
theorem q16 : ((List.range 16).flatMap (longSegment 24)).length=66 := by
  change ((List.range (15+1)).flatMap (longSegment 24)).length=_
  rw [range_count_succ,q15,s15]
theorem q17 : ((List.range 17).flatMap (longSegment 24)).length=66 := by
  change ((List.range (16+1)).flatMap (longSegment 24)).length=_
  rw [range_count_succ,q16,s16]
theorem q18 : ((List.range 18).flatMap (longSegment 24)).length=66 := by
  change ((List.range (17+1)).flatMap (longSegment 24)).length=_
  rw [range_count_succ,q17,s17]
theorem q19 : ((List.range 19).flatMap (longSegment 24)).length=66 := by
  change ((List.range (18+1)).flatMap (longSegment 24)).length=_
  rw [range_count_succ,q18,s18]
theorem q20 : ((List.range 20).flatMap (longSegment 24)).length=66 := by
  change ((List.range (19+1)).flatMap (longSegment 24)).length=_
  rw [range_count_succ,q19,s19]
theorem q21 : ((List.range 21).flatMap (longSegment 24)).length=66 := by
  change ((List.range (20+1)).flatMap (longSegment 24)).length=_
  rw [range_count_succ,q20,s20]
theorem q22 : ((List.range 22).flatMap (longSegment 24)).length=66 := by
  change ((List.range (21+1)).flatMap (longSegment 24)).length=_
  rw [range_count_succ,q21,s21]
theorem q23 : ((List.range 23).flatMap (longSegment 24)).length=66 := by
  change ((List.range (22+1)).flatMap (longSegment 24)).length=_
  rw [range_count_succ,q22,s22]
theorem q24 : ((List.range 24).flatMap (longSegment 24)).length=66 := by
  change ((List.range (23+1)).flatMap (longSegment 24)).length=_
  rw [range_count_succ,q23,s23]
theorem q25 : ((List.range 25).flatMap (longSegment 24)).length=66 := by
  change ((List.range (24+1)).flatMap (longSegment 24)).length=_
  rw [range_count_succ,q24,s24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem single : (singletonProducts 24).length=47 := by
  unfold singletonProducts codes
  rw [show (tuples (fun _ => True) 0 3 24 1).map List.prod = [22, 42, 60, 76, 90, 102, 112, 120, 126, 130, 132, 80, 114, 144, 170, 192, 210, 224, 234, 240, 242, 162, 204, 240, 270, 294, 312, 324, 330, 256, 300, 336, 364, 384, 396, 400, 350, 390, 420, 440, 450, 432, 462, 480, 486, 490, 504, 512] from by cbv]
  have hsort : ([22, 42, 60, 76, 90, 102, 112, 120, 126, 130, 132, 80, 114, 144, 170, 192, 210, 224, 234, 240, 242, 162, 204, 240, 270, 294, 312, 324, 330, 256, 300, 336, 364, 384, 396, 400, 350, 390, 420, 440, 450, 432, 462, 480, 486, 490, 504, 512] : List ℕ).mergeSort (·≤·) = [22, 42, 60, 76, 80, 90, 102, 112, 114, 120, 126, 130, 132, 144, 162, 170, 192, 204, 210, 224, 234, 240, 240, 242, 256, 270, 294, 300, 312, 324, 330, 336, 350, 364, 384, 390, 396, 400, 420, 432, 440, 450, 462, 480, 486, 490, 504, 512] := by
    apply List.Perm.eq_of_pairwise (fun a b _ _ h1 h2=>Nat.le_antisymm h1 h2)
    · exact List.sortedLE_mergeSort.pairwise
    · decide
    · exact (List.mergeSort_perm _ _).trans (by decide)
  rw [hsort]
  cbv
theorem up : 1+(longStrict 24).length+(singletonProducts 24).length≤rows.length := by rw [longStrict_length,q25,single,rlen]
theorem result : Arxiv.«2408.13346».distinctCount 3 24 ≤ Arxiv.«2408.13346».oddCount 3 24 := fastSmall_sound 24 rows cert up
#print axioms result
end Block24
