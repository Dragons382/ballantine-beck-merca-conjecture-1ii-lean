module

public import BlockTools

/-! # BlockCheck21: proof of Ballantine–Beck–Merca Conjecture 1(ii). -/

@[expose] public section
open TripleFinite
namespace Block21
def b0 : List (List ℕ) := [[21], [1, 1, 19], [1, 3, 17], [1, 5, 15], [1, 7, 13], [1, 9, 11], [3, 3, 15], [3, 5, 13], [3, 7, 11], [3, 9, 9], [5, 5, 11], [5, 7, 9], [7, 7, 7], [1, 1, 1, 1, 17], [1, 1, 1, 3, 15], [1, 1, 1, 5, 13], [1, 1, 1, 7, 11], [1, 1, 1, 9, 9], [1, 1, 3, 3, 13], [1, 1, 3, 5, 11]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v0 : b0.all (validOddRow 21) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c0 : b0.map signature = [0, 1000000000000000190000000000361, 1000000000000000510000000002601, 1000000000000000750000000005625, 1000000000000000910000000008281, 1000000000000000990000000009801, 1000000000000001350000000018225, 1000000000000001950000000038025, 1000000000000002310000000053361, 1000000000000002430000000059049, 1000000000000002750000000075625, 1000000000000003150000000099225, 1000000000000003430000000117649, 10000000000000001060000000001738, 10000000000000001900000000006778, 10000000000000002500000000013258, 10000000000000002860000000018298, 10000000000000002980000000020170, 10000000000000003100000000020122, 10000000000000003900000000036058] := by cbv
theorem len0 : b0.length=20 := by rfl
def b1 : List (List ℕ) := [[1, 1, 3, 7, 9], [1, 3, 3, 3, 11], [1, 1, 5, 5, 9], [1, 1, 5, 7, 7], [1, 3, 3, 5, 9], [1, 3, 3, 7, 7], [3, 3, 3, 3, 9], [1, 3, 5, 5, 7], [1, 5, 5, 5, 5], [3, 3, 3, 5, 7], [3, 3, 5, 5, 5], [1, 1, 1, 1, 1, 1, 15], [1, 1, 1, 1, 1, 3, 13], [1, 1, 1, 1, 1, 5, 11], [1, 1, 1, 1, 1, 7, 9], [1, 1, 1, 1, 3, 3, 11], [1, 1, 1, 1, 3, 5, 9], [1, 1, 1, 1, 3, 7, 7], [1, 1, 1, 3, 3, 3, 9], [1, 1, 1, 1, 5, 5, 7]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v1 : b1.all (validOddRow 21) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c1 : b1.map signature = [10000000000000004300000000046138, 10000000000000004500000000033642, 10000000000000004740000000060106, 10000000000000005020000000069850, 10000000000000005340000000049050, 10000000000000005620000000055402, 10000000000000005940000000042282, 10000000000000006060000000062266, 10000000000000006500000000066250, 10000000000000006660000000051786, 10000000000000007100000000055450, 35000000000000002450000000003395, 35000000000000003650000000009395, 35000000000000004450000000016595, 35000000000000004850000000021155, 35000000000000005050000000019675, 35000000000000005890000000030835, 35000000000000006170000000035387, 35000000000000006490000000028027, 35000000000000006610000000043523] := by cbv
theorem len1 : b1.length=20 := by rfl
def b2 : List (List ℕ) := [[1, 1, 1, 3, 3, 5, 7], [1, 1, 1, 3, 5, 5, 5], [1, 1, 3, 3, 3, 3, 7], [1, 1, 3, 3, 3, 5, 5], [1, 3, 3, 3, 3, 3, 5], [3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 13], [1, 1, 1, 1, 1, 1, 1, 3, 11], [1, 1, 1, 1, 1, 1, 1, 5, 9], [1, 1, 1, 1, 1, 1, 1, 7, 7], [1, 1, 1, 1, 1, 1, 3, 3, 9], [1, 1, 1, 1, 1, 1, 3, 5, 7], [1, 1, 1, 1, 1, 1, 5, 5, 5], [1, 1, 1, 1, 1, 3, 3, 3, 7], [1, 1, 1, 1, 1, 3, 3, 5, 5], [1, 1, 1, 1, 3, 3, 3, 3, 5], [1, 1, 1, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 7]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v2 : b2.all (validOddRow 21) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c2 : b2.map signature = [35000000000000007210000000036235, 35000000000000007650000000040403, 35000000000000007810000000031315, 35000000000000008250000000034267, 35000000000000008850000000029475, 35000000000000009450000000025515, 84000000000000004200000000004788, 84000000000000005600000000010388, 84000000000000006440000000016436, 84000000000000006720000000018900, 84000000000000007040000000017300, 84000000000000007760000000023636, 84000000000000008200000000028020, 84000000000000008360000000021236, 84000000000000008800000000024020, 84000000000000009400000000020980, 84000000000000010000000000018388, 165000000000000006150000000005565, 165000000000000007590000000009885, 165000000000000008310000000013773] := by cbv
theorem len2 : b2.length=20 := by rfl
def b3 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 7], [1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 5], [1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 5], [1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v3 : b3.all (validOddRow 21) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c3 : b3.map signature = [165000000000000008910000000013605, 165000000000000009350000000015933, 165000000000000009950000000014357, 165000000000000010550000000012845, 286000000000000008140000000005566, 286000000000000009460000000008206, 286000000000000009900000000009790, 286000000000000010500000000009390, 286000000000000011100000000008670] := by cbv
theorem len3 : b3.length=9 := by rfl
def rows : List (List ℕ) := b0 ++ b1 ++ b2 ++ b3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem cert : lowerCheck 21 rows=true := by
  simp only [lowerCheck,Bool.and_eq_true,rows,List.all_append,List.map_append,v0,v1,v2,v3,c0,c1,c2,c3,Bool.true_and]
  cbv
theorem rlen : rows.length=69 := by simp only [rows,List.length_append,len0,len1,len2,len3] <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s0 : (longSegment 21 0).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s1 : (longSegment 21 1).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s2 : (longSegment 21 2).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s3 : (longSegment 21 3).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s4 : (longSegment 21 4).length=27 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s5 : (longSegment 21 5).length=7 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s6 : (longSegment 21 6).length=0 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s7 : (longSegment 21 7).length=0 := by rw [longSegment_empty 21 7 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s8 : (longSegment 21 8).length=0 := by rw [longSegment_empty 21 8 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s9 : (longSegment 21 9).length=0 := by rw [longSegment_empty 21 9 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s10 : (longSegment 21 10).length=0 := by rw [longSegment_empty 21 10 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s11 : (longSegment 21 11).length=0 := by rw [longSegment_empty 21 11 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s12 : (longSegment 21 12).length=0 := by rw [longSegment_empty 21 12 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s13 : (longSegment 21 13).length=0 := by rw [longSegment_empty 21 13 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s14 : (longSegment 21 14).length=0 := by rw [longSegment_empty 21 14 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s15 : (longSegment 21 15).length=0 := by rw [longSegment_empty 21 15 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s16 : (longSegment 21 16).length=0 := by rw [longSegment_empty 21 16 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s17 : (longSegment 21 17).length=0 := by rw [longSegment_empty 21 17 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s18 : (longSegment 21 18).length=0 := by rw [longSegment_empty 21 18 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s19 : (longSegment 21 19).length=0 := by rw [longSegment_empty 21 19 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s20 : (longSegment 21 20).length=0 := by rw [longSegment_empty 21 20 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s21 : (longSegment 21 21).length=0 := by rw [longSegment_empty 21 21 (by decide)]; rfl
theorem q0 : ((List.range 0).flatMap (longSegment 21)).length=0 := rfl
theorem q1 : ((List.range 1).flatMap (longSegment 21)).length=0 := by
  change ((List.range (0+1)).flatMap (longSegment 21)).length=_
  rw [range_count_succ,q0,s0]
theorem q2 : ((List.range 2).flatMap (longSegment 21)).length=0 := by
  change ((List.range (1+1)).flatMap (longSegment 21)).length=_
  rw [range_count_succ,q1,s1]
theorem q3 : ((List.range 3).flatMap (longSegment 21)).length=0 := by
  change ((List.range (2+1)).flatMap (longSegment 21)).length=_
  rw [range_count_succ,q2,s2]
theorem q4 : ((List.range 4).flatMap (longSegment 21)).length=0 := by
  change ((List.range (3+1)).flatMap (longSegment 21)).length=_
  rw [range_count_succ,q3,s3]
theorem q5 : ((List.range 5).flatMap (longSegment 21)).length=27 := by
  change ((List.range (4+1)).flatMap (longSegment 21)).length=_
  rw [range_count_succ,q4,s4]
theorem q6 : ((List.range 6).flatMap (longSegment 21)).length=34 := by
  change ((List.range (5+1)).flatMap (longSegment 21)).length=_
  rw [range_count_succ,q5,s5]
theorem q7 : ((List.range 7).flatMap (longSegment 21)).length=34 := by
  change ((List.range (6+1)).flatMap (longSegment 21)).length=_
  rw [range_count_succ,q6,s6]
theorem q8 : ((List.range 8).flatMap (longSegment 21)).length=34 := by
  change ((List.range (7+1)).flatMap (longSegment 21)).length=_
  rw [range_count_succ,q7,s7]
theorem q9 : ((List.range 9).flatMap (longSegment 21)).length=34 := by
  change ((List.range (8+1)).flatMap (longSegment 21)).length=_
  rw [range_count_succ,q8,s8]
theorem q10 : ((List.range 10).flatMap (longSegment 21)).length=34 := by
  change ((List.range (9+1)).flatMap (longSegment 21)).length=_
  rw [range_count_succ,q9,s9]
theorem q11 : ((List.range 11).flatMap (longSegment 21)).length=34 := by
  change ((List.range (10+1)).flatMap (longSegment 21)).length=_
  rw [range_count_succ,q10,s10]
theorem q12 : ((List.range 12).flatMap (longSegment 21)).length=34 := by
  change ((List.range (11+1)).flatMap (longSegment 21)).length=_
  rw [range_count_succ,q11,s11]
theorem q13 : ((List.range 13).flatMap (longSegment 21)).length=34 := by
  change ((List.range (12+1)).flatMap (longSegment 21)).length=_
  rw [range_count_succ,q12,s12]
theorem q14 : ((List.range 14).flatMap (longSegment 21)).length=34 := by
  change ((List.range (13+1)).flatMap (longSegment 21)).length=_
  rw [range_count_succ,q13,s13]
theorem q15 : ((List.range 15).flatMap (longSegment 21)).length=34 := by
  change ((List.range (14+1)).flatMap (longSegment 21)).length=_
  rw [range_count_succ,q14,s14]
theorem q16 : ((List.range 16).flatMap (longSegment 21)).length=34 := by
  change ((List.range (15+1)).flatMap (longSegment 21)).length=_
  rw [range_count_succ,q15,s15]
theorem q17 : ((List.range 17).flatMap (longSegment 21)).length=34 := by
  change ((List.range (16+1)).flatMap (longSegment 21)).length=_
  rw [range_count_succ,q16,s16]
theorem q18 : ((List.range 18).flatMap (longSegment 21)).length=34 := by
  change ((List.range (17+1)).flatMap (longSegment 21)).length=_
  rw [range_count_succ,q17,s17]
theorem q19 : ((List.range 19).flatMap (longSegment 21)).length=34 := by
  change ((List.range (18+1)).flatMap (longSegment 21)).length=_
  rw [range_count_succ,q18,s18]
theorem q20 : ((List.range 20).flatMap (longSegment 21)).length=34 := by
  change ((List.range (19+1)).flatMap (longSegment 21)).length=_
  rw [range_count_succ,q19,s19]
theorem q21 : ((List.range 21).flatMap (longSegment 21)).length=34 := by
  change ((List.range (20+1)).flatMap (longSegment 21)).length=_
  rw [range_count_succ,q20,s20]
theorem q22 : ((List.range 22).flatMap (longSegment 21)).length=34 := by
  change ((List.range (21+1)).flatMap (longSegment 21)).length=_
  rw [range_count_succ,q21,s21]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem single : (singletonProducts 21).length=34 := by
  unfold singletonProducts codes
  rw [show (tuples (fun _ => True) 0 3 21 1).map List.prod = [19, 36, 51, 64, 75, 84, 91, 96, 99, 100, 68, 96, 120, 140, 156, 168, 176, 180, 135, 168, 195, 216, 231, 240, 243, 208, 240, 264, 280, 288, 275, 300, 315, 320, 324, 336, 343] from by cbv]
  have hsort : ([19, 36, 51, 64, 75, 84, 91, 96, 99, 100, 68, 96, 120, 140, 156, 168, 176, 180, 135, 168, 195, 216, 231, 240, 243, 208, 240, 264, 280, 288, 275, 300, 315, 320, 324, 336, 343] : List ℕ).mergeSort (·≤·) = [19, 36, 51, 64, 68, 75, 84, 91, 96, 96, 99, 100, 120, 135, 140, 156, 168, 168, 176, 180, 195, 208, 216, 231, 240, 240, 243, 264, 275, 280, 288, 300, 315, 320, 324, 336, 343] := by
    apply List.Perm.eq_of_pairwise (fun a b _ _ h1 h2=>Nat.le_antisymm h1 h2)
    · exact List.sortedLE_mergeSort.pairwise
    · decide
    · exact (List.mergeSort_perm _ _).trans (by decide)
  rw [hsort]
  cbv
theorem up : 1+(longStrict 21).length+(singletonProducts 21).length≤rows.length := by rw [longStrict_length,q22,single,rlen]
theorem result : Arxiv.«2408.13346».distinctCount 3 21 ≤ Arxiv.«2408.13346».oddCount 3 21 := fastSmall_sound 21 rows cert up
#print axioms result
end Block21
