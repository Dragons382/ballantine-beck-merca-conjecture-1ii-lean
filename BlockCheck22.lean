module

public import BlockTools

/-! # BlockCheck22: proof of Ballantine–Beck–Merca Conjecture 1(ii). -/

@[expose] public section
open TripleFinite
namespace Block22
def b0 : List (List ℕ) := [[11, 11], [1, 1, 1, 19], [1, 1, 3, 17], [1, 1, 5, 15], [1, 1, 7, 13], [1, 1, 9, 11], [1, 3, 3, 15], [1, 3, 5, 13], [1, 3, 7, 11], [3, 3, 3, 13], [1, 3, 9, 9], [1, 5, 5, 11], [1, 5, 7, 9], [3, 3, 5, 11], [1, 7, 7, 7], [3, 3, 7, 9], [3, 5, 5, 9], [3, 5, 7, 7], [5, 5, 5, 7], [1, 1, 1, 1, 1, 17]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v0 : b0.all (validOddRow 22) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c0 : b0.map signature = [0, 4000000000000000580000000001084, 4000000000000001220000000005500, 4000000000000001700000000011500, 4000000000000002020000000016780, 4000000000000002180000000019804, 4000000000000002340000000022356, 4000000000000003140000000043996, 4000000000000003620000000060820, 4000000000000003780000000041796, 4000000000000003780000000067068, 4000000000000004100000000082300, 4000000000000004580000000106444, 4000000000000004740000000066276, 4000000000000004900000000124852, 4000000000000005220000000081972, 4000000000000005700000000092700, 4000000000000006020000000103684, 4000000000000006500000000107500, 20000000000000001800000000002900] := by cbv
theorem len0 : b0.length=20 := by rfl
def b1 : List (List ℕ) := [[1, 1, 1, 1, 3, 15], [1, 1, 1, 1, 5, 13], [1, 1, 1, 1, 7, 11], [1, 1, 1, 3, 3, 13], [1, 1, 1, 1, 9, 9], [1, 1, 1, 3, 5, 11], [1, 1, 1, 3, 7, 9], [1, 1, 3, 3, 3, 11], [1, 1, 1, 5, 5, 9], [1, 1, 1, 5, 7, 7], [1, 1, 3, 3, 5, 9], [1, 1, 3, 3, 7, 7], [1, 3, 3, 3, 3, 9], [1, 1, 3, 5, 5, 7], [1, 1, 5, 5, 5, 5], [1, 3, 3, 3, 5, 7], [1, 3, 3, 5, 5, 5], [3, 3, 3, 3, 3, 7], [3, 3, 3, 3, 5, 5], [1, 1, 1, 1, 1, 1, 1, 15]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v1 : b1.all (validOddRow 22) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c1 : b1.map signature = [20000000000000002920000000009508, 20000000000000003720000000018068, 20000000000000004200000000024740, 20000000000000004360000000023620, 20000000000000004360000000027220, 20000000000000005320000000040708, 20000000000000005800000000051556, 20000000000000005960000000037300, 20000000000000006280000000065044, 20000000000000006600000000074948, 20000000000000006920000000053188, 20000000000000007240000000059764, 20000000000000007560000000045684, 20000000000000007720000000066340, 20000000000000008200000000070100, 20000000000000008360000000055252, 20000000000000008840000000058756, 20000000000000009000000000046980, 20000000000000009480000000049716, 56000000000000003500000000004760] := by cbv
theorem len1 : b1.length=20 := by rfl
def b2 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 3, 13], [1, 1, 1, 1, 1, 1, 5, 11], [1, 1, 1, 1, 1, 1, 7, 9], [1, 1, 1, 1, 1, 3, 3, 11], [1, 1, 1, 1, 1, 3, 5, 9], [1, 1, 1, 1, 1, 3, 7, 7], [1, 1, 1, 1, 3, 3, 3, 9], [1, 1, 1, 1, 1, 5, 5, 7], [1, 1, 1, 1, 3, 3, 5, 7], [1, 1, 1, 1, 3, 5, 5, 5], [1, 1, 1, 3, 3, 3, 3, 7], [1, 1, 1, 3, 3, 3, 5, 5], [1, 1, 3, 3, 3, 3, 3, 5], [1, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 13], [1, 1, 1, 1, 1, 1, 1, 1, 3, 11], [1, 1, 1, 1, 1, 1, 1, 1, 5, 9], [1, 1, 1, 1, 1, 1, 1, 1, 7, 7], [1, 1, 1, 1, 1, 1, 1, 3, 3, 9], [1, 1, 1, 1, 1, 1, 1, 3, 5, 7]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v2 : b2.all (validOddRow 22) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c2 : b2.map signature = [56000000000000004940000000011816, 56000000000000005900000000020360, 56000000000000006380000000025784, 56000000000000006540000000022496, 56000000000000007500000000034280, 56000000000000007820000000039104, 56000000000000008140000000030784, 56000000000000008300000000047000, 56000000000000008940000000039152, 56000000000000009420000000043208, 56000000000000009580000000033736, 56000000000000010060000000036640, 56000000000000010700000000031480, 56000000000000011340000000027216, 120000000000000005520000000006168, 120000000000000007120000000012408, 120000000000000008080000000019224, 120000000000000008400000000022008, 120000000000000008720000000019448, 120000000000000009520000000026040] := by cbv
theorem len2 : b2.length=20 := by rfl
def b3 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 5, 5, 5], [1, 1, 1, 1, 1, 1, 3, 3, 3, 7], [1, 1, 1, 1, 1, 1, 3, 3, 5, 5], [1, 1, 1, 1, 1, 3, 3, 3, 3, 5], [1, 1, 1, 1, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 5], [1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 5], [1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v3 : b3.all (validOddRow 22) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c3 : b3.map signature = [120000000000000010000000000030360, 120000000000000010160000000023192, 120000000000000010640000000025976, 120000000000000011280000000022616, 120000000000000011920000000019768, 220000000000000007700000000006820, 220000000000000009300000000011460, 220000000000000010100000000015700, 220000000000000010740000000015132, 220000000000000011220000000017508, 220000000000000011860000000015660, 220000000000000012500000000013940, 364000000000000009880000000006604, 364000000000000011320000000009340, 364000000000000011800000000011020, 364000000000000012440000000010396, 364000000000000013080000000009516, 560000000000000011900000000005600, 560000000000000013020000000006608, 560000000000000013660000000006280] := by cbv
theorem len3 : b3.length=20 := by rfl
def b4 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v4 : b4.all (validOddRow 22) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c4 : b4.map signature = [816000000000000013600000000004080, 816000000000000014240000000004016] := by cbv
theorem len4 : b4.length=2 := by rfl
def rows : List (List ℕ) := b0 ++ b1 ++ b2 ++ b3 ++ b4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem cert : lowerCheck 22 rows=true := by
  simp only [lowerCheck,Bool.and_eq_true,rows,List.all_append,List.map_append,v0,v1,v2,v3,v4,c0,c1,c2,c3,c4,Bool.true_and]
  cbv
theorem rlen : rows.length=82 := by simp only [rows,List.length_append,len0,len1,len2,len3,len4] <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s0 : (longSegment 22 0).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s1 : (longSegment 22 1).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s2 : (longSegment 22 2).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s3 : (longSegment 22 3).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s4 : (longSegment 22 4).length=34 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s5 : (longSegment 22 5).length=7 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s6 : (longSegment 22 6).length=1 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s7 : (longSegment 22 7).length=0 := by rw [longSegment_empty 22 7 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s8 : (longSegment 22 8).length=0 := by rw [longSegment_empty 22 8 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s9 : (longSegment 22 9).length=0 := by rw [longSegment_empty 22 9 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s10 : (longSegment 22 10).length=0 := by rw [longSegment_empty 22 10 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s11 : (longSegment 22 11).length=0 := by rw [longSegment_empty 22 11 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s12 : (longSegment 22 12).length=0 := by rw [longSegment_empty 22 12 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s13 : (longSegment 22 13).length=0 := by rw [longSegment_empty 22 13 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s14 : (longSegment 22 14).length=0 := by rw [longSegment_empty 22 14 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s15 : (longSegment 22 15).length=0 := by rw [longSegment_empty 22 15 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s16 : (longSegment 22 16).length=0 := by rw [longSegment_empty 22 16 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s17 : (longSegment 22 17).length=0 := by rw [longSegment_empty 22 17 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s18 : (longSegment 22 18).length=0 := by rw [longSegment_empty 22 18 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s19 : (longSegment 22 19).length=0 := by rw [longSegment_empty 22 19 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s20 : (longSegment 22 20).length=0 := by rw [longSegment_empty 22 20 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s21 : (longSegment 22 21).length=0 := by rw [longSegment_empty 22 21 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s22 : (longSegment 22 22).length=0 := by rw [longSegment_empty 22 22 (by decide)]; rfl
theorem q0 : ((List.range 0).flatMap (longSegment 22)).length=0 := rfl
theorem q1 : ((List.range 1).flatMap (longSegment 22)).length=0 := by
  change ((List.range (0+1)).flatMap (longSegment 22)).length=_
  rw [range_count_succ,q0,s0]
theorem q2 : ((List.range 2).flatMap (longSegment 22)).length=0 := by
  change ((List.range (1+1)).flatMap (longSegment 22)).length=_
  rw [range_count_succ,q1,s1]
theorem q3 : ((List.range 3).flatMap (longSegment 22)).length=0 := by
  change ((List.range (2+1)).flatMap (longSegment 22)).length=_
  rw [range_count_succ,q2,s2]
theorem q4 : ((List.range 4).flatMap (longSegment 22)).length=0 := by
  change ((List.range (3+1)).flatMap (longSegment 22)).length=_
  rw [range_count_succ,q3,s3]
theorem q5 : ((List.range 5).flatMap (longSegment 22)).length=34 := by
  change ((List.range (4+1)).flatMap (longSegment 22)).length=_
  rw [range_count_succ,q4,s4]
theorem q6 : ((List.range 6).flatMap (longSegment 22)).length=41 := by
  change ((List.range (5+1)).flatMap (longSegment 22)).length=_
  rw [range_count_succ,q5,s5]
theorem q7 : ((List.range 7).flatMap (longSegment 22)).length=42 := by
  change ((List.range (6+1)).flatMap (longSegment 22)).length=_
  rw [range_count_succ,q6,s6]
theorem q8 : ((List.range 8).flatMap (longSegment 22)).length=42 := by
  change ((List.range (7+1)).flatMap (longSegment 22)).length=_
  rw [range_count_succ,q7,s7]
theorem q9 : ((List.range 9).flatMap (longSegment 22)).length=42 := by
  change ((List.range (8+1)).flatMap (longSegment 22)).length=_
  rw [range_count_succ,q8,s8]
theorem q10 : ((List.range 10).flatMap (longSegment 22)).length=42 := by
  change ((List.range (9+1)).flatMap (longSegment 22)).length=_
  rw [range_count_succ,q9,s9]
theorem q11 : ((List.range 11).flatMap (longSegment 22)).length=42 := by
  change ((List.range (10+1)).flatMap (longSegment 22)).length=_
  rw [range_count_succ,q10,s10]
theorem q12 : ((List.range 12).flatMap (longSegment 22)).length=42 := by
  change ((List.range (11+1)).flatMap (longSegment 22)).length=_
  rw [range_count_succ,q11,s11]
theorem q13 : ((List.range 13).flatMap (longSegment 22)).length=42 := by
  change ((List.range (12+1)).flatMap (longSegment 22)).length=_
  rw [range_count_succ,q12,s12]
theorem q14 : ((List.range 14).flatMap (longSegment 22)).length=42 := by
  change ((List.range (13+1)).flatMap (longSegment 22)).length=_
  rw [range_count_succ,q13,s13]
theorem q15 : ((List.range 15).flatMap (longSegment 22)).length=42 := by
  change ((List.range (14+1)).flatMap (longSegment 22)).length=_
  rw [range_count_succ,q14,s14]
theorem q16 : ((List.range 16).flatMap (longSegment 22)).length=42 := by
  change ((List.range (15+1)).flatMap (longSegment 22)).length=_
  rw [range_count_succ,q15,s15]
theorem q17 : ((List.range 17).flatMap (longSegment 22)).length=42 := by
  change ((List.range (16+1)).flatMap (longSegment 22)).length=_
  rw [range_count_succ,q16,s16]
theorem q18 : ((List.range 18).flatMap (longSegment 22)).length=42 := by
  change ((List.range (17+1)).flatMap (longSegment 22)).length=_
  rw [range_count_succ,q17,s17]
theorem q19 : ((List.range 19).flatMap (longSegment 22)).length=42 := by
  change ((List.range (18+1)).flatMap (longSegment 22)).length=_
  rw [range_count_succ,q18,s18]
theorem q20 : ((List.range 20).flatMap (longSegment 22)).length=42 := by
  change ((List.range (19+1)).flatMap (longSegment 22)).length=_
  rw [range_count_succ,q19,s19]
theorem q21 : ((List.range 21).flatMap (longSegment 22)).length=42 := by
  change ((List.range (20+1)).flatMap (longSegment 22)).length=_
  rw [range_count_succ,q20,s20]
theorem q22 : ((List.range 22).flatMap (longSegment 22)).length=42 := by
  change ((List.range (21+1)).flatMap (longSegment 22)).length=_
  rw [range_count_succ,q21,s21]
theorem q23 : ((List.range 23).flatMap (longSegment 22)).length=42 := by
  change ((List.range (22+1)).flatMap (longSegment 22)).length=_
  rw [range_count_succ,q22,s22]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem single : (singletonProducts 22).length=39 := by
  unfold singletonProducts codes
  rw [show (tuples (fun _ => True) 0 3 22 1).map List.prod = [20, 38, 54, 68, 80, 90, 98, 104, 108, 110, 72, 102, 128, 150, 168, 182, 192, 198, 200, 144, 180, 210, 234, 252, 264, 270, 224, 260, 288, 308, 320, 324, 300, 330, 350, 360, 360, 378, 384, 392] from by cbv]
  have hsort : ([20, 38, 54, 68, 80, 90, 98, 104, 108, 110, 72, 102, 128, 150, 168, 182, 192, 198, 200, 144, 180, 210, 234, 252, 264, 270, 224, 260, 288, 308, 320, 324, 300, 330, 350, 360, 360, 378, 384, 392] : List ℕ).mergeSort (·≤·) = [20, 38, 54, 68, 72, 80, 90, 98, 102, 104, 108, 110, 128, 144, 150, 168, 180, 182, 192, 198, 200, 210, 224, 234, 252, 260, 264, 270, 288, 300, 308, 320, 324, 330, 350, 360, 360, 378, 384, 392] := by
    apply List.Perm.eq_of_pairwise (fun a b _ _ h1 h2=>Nat.le_antisymm h1 h2)
    · exact List.sortedLE_mergeSort.pairwise
    · decide
    · exact (List.mergeSort_perm _ _).trans (by decide)
  rw [hsort]
  cbv
theorem up : 1+(longStrict 22).length+(singletonProducts 22).length≤rows.length := by rw [longStrict_length,q23,single,rlen]
theorem result : Arxiv.«2408.13346».distinctCount 3 22 ≤ Arxiv.«2408.13346».oddCount 3 22 := fastSmall_sound 22 rows cert up
#print axioms result
end Block22
