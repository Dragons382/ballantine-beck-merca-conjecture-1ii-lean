module

public import MidBlocks

/-! # MidCase40: proof of Ballantine–Beck–Merca Conjecture 1(ii). -/

@[expose] public section
open TripleFinite
namespace MidCase40
def b0 : List (List ℕ) := [[1, 39], [1, 1, 3, 3, 3, 29], [1, 1, 3, 3, 5, 27], [1, 3, 3, 3, 3, 27], [1, 1, 3, 3, 7, 25], [1, 1, 3, 5, 5, 25], [1, 3, 3, 3, 5, 25], [1, 1, 3, 3, 9, 23], [3, 3, 3, 3, 3, 25], [1, 1, 3, 3, 11, 21], [1, 1, 3, 5, 7, 23], [1, 1, 3, 3, 13, 19], [1, 1, 5, 5, 5, 23], [1, 3, 3, 3, 7, 23], [1, 1, 3, 3, 15, 17], [1, 3, 3, 5, 5, 23], [1, 1, 3, 5, 9, 21], [1, 1, 3, 7, 7, 21], [3, 3, 3, 3, 5, 23], [1, 3, 3, 3, 9, 21]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v0 : b0.all (validLossRow 40) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c0 : b0.map signature = [0, 20000000000000014240000000251860, 20000000000000018080000000453652, 20000000000000019440000000383940, 20000000000000021280000000692212, 20000000000000022480000000754084, 20000000000000023840000000613972, 20000000000000023840000000929140, 20000000000000025200000000513540, 20000000000000025760000001133716, 20000000000000026080000001103572, 20000000000000027040000001282900, 20000000000000027280000001091204, 20000000000000027440000000882820, 20000000000000027680000001361332, 20000000000000028640000000902452, 20000000000000028880000001439908, 20000000000000029920000001570900, 20000000000000030000000000748260, 20000000000000030240000001142100] := by cbv
theorem l0 : b0.length=20 := by rfl
def b1 : List (List ℕ) := [[1, 1, 3, 5, 11, 19], [1, 1, 5, 5, 7, 21], [1, 1, 3, 5, 13, 17], [1, 3, 3, 3, 11, 19], [1, 3, 3, 5, 7, 21], [1, 1, 3, 5, 15, 15], [1, 1, 3, 7, 9, 19], [1, 3, 3, 3, 13, 17], [1, 3, 5, 5, 5, 21], [3, 3, 3, 3, 7, 21], [1, 3, 3, 3, 15, 15], [1, 1, 5, 5, 9, 19], [1, 1, 3, 7, 11, 17], [3, 3, 3, 5, 5, 21], [1, 1, 5, 7, 7, 19], [1, 3, 3, 5, 9, 19], [1, 1, 3, 9, 9, 17], [1, 1, 3, 7, 13, 15], [1, 1, 5, 5, 11, 17], [1, 3, 3, 7, 7, 19]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v1 : b1.all (validLossRow 40) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c1 : b1.map signature = [20000000000000030880000001714708, 20000000000000031120000001480708, 20000000000000032080000001893412, 20000000000000032240000001354180, 20000000000000032480000001234612, 20000000000000032480000001955284, 20000000000000032800000002002036, 20000000000000033440000001492180, 20000000000000033680000001196644, 20000000000000033840000001018980, 20000000000000033840000001539972, 20000000000000034000000001842724, 20000000000000034720000002327860, 20000000000000035040000001007892, 20000000000000035040000001910228, 20000000000000035360000001542868, 20000000000000035600000002491876, 20000000000000035680000002502292, 20000000000000035920000002117348, 20000000000000036400000001630084] := by cbv
theorem l1 : b1.length=20 := by rfl
def b2 : List (List ℕ) := [[3, 3, 3, 3, 9, 19], [1, 1, 5, 5, 13, 15], [1, 3, 3, 5, 11, 17], [1, 1, 3, 9, 11, 15], [1, 3, 5, 5, 7, 19], [1, 1, 5, 7, 9, 17], [1, 1, 3, 9, 13, 13], [1, 3, 3, 5, 13, 15], [1, 1, 3, 11, 11, 13], [3, 3, 3, 3, 11, 17], [1, 5, 5, 5, 5, 19], [1, 1, 7, 7, 7, 17], [3, 3, 3, 5, 7, 19], [1, 3, 3, 7, 9, 17], [1, 1, 5, 7, 11, 15], [3, 3, 3, 3, 13, 15], [1, 1, 5, 7, 13, 13], [3, 3, 5, 5, 5, 19], [1, 3, 5, 5, 9, 17], [1, 1, 5, 9, 9, 15]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v2 : b2.all (validLossRow 40) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c2 : b2.map signature = [20000000000000036720000001270404, 20000000000000036880000002264644, 20000000000000037280000001776532, 20000000000000037280000002821108, 20000000000000037600000001532980, 20000000000000037840000002289988, 20000000000000037840000002936740, 20000000000000038240000001901812, 20000000000000038560000003093076, 20000000000000038640000001461060, 20000000000000038800000001456100, 20000000000000038880000002299124, 20000000000000038960000001303012, 20000000000000039200000001977844, 20000000000000039520000002547028, 20000000000000039600000001563300, 20000000000000040080000002637572, 20000000000000040160000001248916, 20000000000000040400000001830820, 20000000000000040400000002657284] := by cbv
theorem l2 : b2.length=20 := by rfl
def b3 : List (List ℕ) := [[1, 3, 3, 7, 11, 15], [1, 3, 5, 7, 7, 17], [1, 3, 3, 7, 13, 13], [1, 1, 7, 7, 9, 15], [1, 1, 5, 9, 11, 13], [3, 3, 3, 5, 9, 17], [1, 3, 3, 9, 9, 15], [1, 3, 5, 5, 11, 15], [1, 1, 5, 11, 11, 11], [1, 5, 5, 5, 7, 17], [1, 3, 5, 5, 13, 13], [1, 1, 7, 7, 11, 13], [3, 3, 3, 7, 7, 17], [1, 3, 3, 9, 11, 13], [3, 3, 3, 5, 11, 15], [1, 1, 7, 9, 9, 13], [1, 3, 3, 11, 11, 11], [3, 3, 5, 5, 7, 17], [3, 3, 3, 5, 13, 13], [1, 3, 5, 7, 9, 15]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v3 : b3.all (validLossRow 40) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c3 : b3.map signature = [20000000000000040880000002212612, 20000000000000041440000001869652, 20000000000000041440000002295220, 20000000000000041440000002622388, 20000000000000041680000002861668, 20000000000000041760000001563732, 20000000000000041760000002331828, 20000000000000042080000002032564, 20000000000000042400000002976020, 20000000000000042640000001752836, 20000000000000042640000002103652, 20000000000000042720000002803220, 20000000000000042800000001618180, 20000000000000043040000002528020, 20000000000000043440000001740132, 20000000000000043600000002872516, 20000000000000043760000002642116, 20000000000000044000000001521076, 20000000000000044000000001802260, 20000000000000044000000002147860] := by cbv
theorem l3 : b3.length=20 := by rfl
def b4 : List (List ℕ) := [[1, 1, 7, 9, 11, 11], [1, 3, 7, 7, 7, 15], [3, 5, 5, 5, 5, 17], [1, 5, 5, 5, 9, 15], [1, 1, 9, 9, 9, 11], [1, 3, 5, 7, 11, 13], [3, 3, 3, 7, 9, 15], [1, 3, 5, 9, 9, 13], [1, 5, 5, 7, 7, 15], [1, 5, 5, 5, 11, 13], [3, 3, 5, 5, 9, 15], [3, 3, 3, 7, 11, 13], [1, 3, 5, 9, 11, 11], [1, 3, 7, 7, 9, 13], [3, 3, 3, 9, 9, 13], [3, 3, 5, 7, 7, 15], [3, 3, 5, 5, 11, 13], [1, 3, 7, 7, 11, 11], [3, 3, 3, 9, 11, 11], [1, 5, 5, 7, 9, 13]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v4 : b4.all (validLossRow 40) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c4 : b4.map signature = [20000000000000044320000002964340, 20000000000000045040000002144452, 20000000000000045200000001440100, 20000000000000045200000001999300, 20000000000000045200000003011620, 20000000000000045280000002303092, 20000000000000045360000001876932, 20000000000000046160000002382628, 20000000000000046240000002005876, 20000000000000046480000002137124, 20000000000000046560000001746036, 20000000000000046640000002020900, 20000000000000046880000002468308, 20000000000000047200000002350804, 20000000000000047520000002106324, 20000000000000047600000001765156, 20000000000000047840000001871572, 20000000000000047920000002426500, 20000000000000048240000002189700, 20000000000000048400000002196100] := by cbv
theorem l4 : b4.length=20 := by rfl
def b5 : List (List ℕ) := [[3, 5, 5, 5, 7, 15], [1, 3, 7, 9, 9, 11], [1, 5, 5, 7, 11, 11], [1, 5, 7, 7, 7, 13], [1, 3, 9, 9, 9, 9], [3, 3, 5, 7, 9, 13], [5, 5, 5, 5, 5, 15], [1, 5, 5, 9, 9, 11], [3, 3, 5, 7, 11, 11], [3, 3, 7, 7, 7, 13], [3, 5, 5, 5, 9, 13], [1, 5, 7, 7, 9, 11], [3, 3, 5, 9, 9, 11], [3, 5, 5, 5, 11, 11], [1, 5, 7, 9, 9, 9], [3, 5, 5, 7, 7, 13], [1, 7, 7, 7, 7, 11], [3, 3, 7, 7, 9, 11], [1, 7, 7, 7, 9, 9], [5, 5, 5, 5, 7, 13]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v5 : b5.all (validLossRow 40) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c5 : b5.map signature = [20000000000000048800000001657300, 20000000000000048800000002479156, 20000000000000049120000002265908, 20000000000000049440000002176052, 20000000000000049680000002522340, 20000000000000049760000001946932, 20000000000000050000000001562500, 20000000000000050000000002319844, 20000000000000050480000002013412, 20000000000000050800000001937380, 20000000000000050960000001819876, 20000000000000051040000002284948, 20000000000000051360000002071188, 20000000000000051680000001879444, 20000000000000051920000002324548, 20000000000000052000000001817236, 20000000000000052080000002251844, 20000000000000052400000002045764, 20000000000000052960000002286580, 20000000000000053200000001708100] := by cbv
theorem l5 : b5.length=20 := by rfl
def b6 : List (List ℕ) := [[3, 3, 7, 9, 9, 9], [3, 5, 5, 7, 9, 11], [3, 5, 5, 9, 9, 9], [3, 5, 7, 7, 7, 11], [5, 5, 5, 5, 9, 11], [3, 5, 7, 7, 9, 9], [5, 5, 5, 7, 7, 11], [3, 7, 7, 7, 7, 9], [5, 5, 5, 7, 9, 9]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v6 : b6.all (validLossRow 40) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c6 : b6.map signature = [20000000000000053280000002088180, 20000000000000053600000001917940, 20000000000000054480000001959588, 20000000000000054640000001899172, 20000000000000054800000001800100, 20000000000000055520000001934932, 20000000000000055840000001786196, 20000000000000056560000001910020, 20000000000000056720000001820164] := by cbv
theorem l6 : b6.length=9 := by rfl
def rows : List (List ℕ) := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6
theorem rv : rows.all (validLossRow 40)=true := by
  simp only [rows,List.all_append,v0,v1,v2,v3,v4,v5,v6,Bool.true_and]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem rs : strictAdj (rows.map signature)=true := by
  simp only [rows,List.map_append,c0,c1,c2,c3,c4,c5,c6]
  cbv
theorem rlen : rows.length=129 := by
  simp only [rows,List.length_append,l0,l1,l2,l3,l4,l5,l6] <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s1_0 : segmentCount 40 1 0=0 := by exact segmentCount_zero_parity 40 1 0 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s1_1 : segmentCount 40 1 1=0 := by exact segmentCount_zero_parity 40 1 1 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s1_2 : segmentCount 40 1 2=0 := by exact segmentCount_zero_parity 40 1 2 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s2_0 : segmentCount 40 2 0=9 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s2_1 : segmentCount 40 2 1=1 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s2_2 : segmentCount 40 2 2=0 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s3_0 : segmentCount 40 3 0=0 := by exact segmentCount_zero_parity 40 3 0 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s3_1 : segmentCount 40 3 1=0 := by exact segmentCount_zero_parity 40 3 1 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s3_2 : segmentCount 40 3 2=0 := by exact segmentCount_zero_parity 40 3 2 (by decide)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s6_0 : segmentCount 40 6 0=44 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s6_1 : segmentCount 40 6 1=47 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s6_2 : segmentCount 40 6 2=39 := by cbv
theorem rawLen : (lossTuples 40).length=140 := by
  rw [lossTuples_len,s1_0,s1_1,s1_2,s2_0,s2_1,s2_2,s3_0,s3_1,s3_2,s6_0,s6_1,s6_2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem hw : (badWitnesses 40).Nodup ∧ ∀ s∈badWitnesses 40, witnessValid 40 s := by
  apply of_decide_eq_true
  cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem wlen : (badWitnesses 40).length=11 := by cbv
theorem hb : (lossTuples 40).length ≤ (badWitnesses 40).length+rows.length := by
  rw [rawLen,wlen,rlen]
theorem result : Arxiv.«2408.13346».distinctCount 3 40 ≤ Arxiv.«2408.13346».oddCount 3 40 :=
  midBlocks_sound 40 (by decide) (by decide) rows rv rs hw.1 hw.2 hb
#print axioms result
end MidCase40
