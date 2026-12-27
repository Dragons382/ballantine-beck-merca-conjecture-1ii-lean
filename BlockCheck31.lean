module

public import BlockTools

/-! # BlockCheck31: proof of Ballantine–Beck–Merca Conjecture 1(ii). -/

@[expose] public section
open TripleFinite
namespace Block31
def b0 : List (List ℕ) := [[31], [1, 1, 29], [1, 3, 27], [1, 5, 25], [1, 7, 23], [1, 9, 21], [1, 11, 19], [1, 13, 17], [3, 3, 25], [3, 5, 23], [3, 7, 21], [3, 9, 19], [5, 5, 21], [3, 11, 17], [3, 13, 15], [5, 7, 19], [5, 9, 17], [5, 11, 15], [7, 7, 17], [5, 13, 13]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v0 : b0.all (validOddRow 31) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c0 : b0.map signature = [0, 1000000000000000290000000000841, 1000000000000000810000000006561, 1000000000000001250000000015625, 1000000000000001610000000025921, 1000000000000001890000000035721, 1000000000000002090000000043681, 1000000000000002210000000048841, 1000000000000002250000000050625, 1000000000000003450000000119025, 1000000000000004410000000194481, 1000000000000005130000000263169, 1000000000000005250000000275625, 1000000000000005610000000314721, 1000000000000005850000000342225, 1000000000000006650000000442225, 1000000000000007650000000585225, 1000000000000008250000000680625, 1000000000000008330000000693889, 1000000000000008450000000714025] := by cbv
theorem len0 : b0.length=20 := by rfl
def b1 : List (List ℕ) := [[7, 9, 15], [7, 11, 13], [9, 9, 13], [9, 11, 11], [1, 1, 1, 1, 27], [1, 1, 1, 3, 25], [1, 1, 1, 5, 23], [1, 1, 1, 7, 21], [1, 1, 3, 3, 23], [1, 1, 1, 9, 19], [1, 1, 1, 11, 17], [1, 1, 1, 13, 15], [1, 1, 3, 5, 21], [1, 3, 3, 3, 21], [1, 1, 3, 7, 19], [1, 1, 5, 5, 19], [1, 1, 3, 9, 17], [1, 1, 3, 11, 15], [1, 1, 3, 13, 13], [1, 3, 3, 5, 19]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v1 : b1.all (validOddRow 31) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c1 : b1.map signature = [1000000000000009450000000893025, 1000000000000010010000001002001, 1000000000000010530000001108809, 1000000000000010890000001185921, 10000000000000001660000000004378, 10000000000000003100000000018778, 10000000000000004300000000041338, 10000000000000005260000000066298, 10000000000000005300000000062602, 10000000000000005980000000089050, 10000000000000006460000000106138, 10000000000000006700000000115258, 10000000000000007100000000130138, 10000000000000008100000000120042, 10000000000000008500000000202378, 10000000000000009340000000263386, 10000000000000009500000000264538, 10000000000000010100000000306058, 10000000000000010300000000320602, 10000000000000010340000000209770] := by cbv
theorem len1 : b1.length=20 := by rfl
def b2 : List (List ℕ) := [[1, 1, 5, 7, 17], [3, 3, 3, 3, 19], [1, 3, 3, 7, 17], [1, 1, 5, 9, 15], [1, 1, 5, 11, 13], [1, 1, 7, 7, 15], [1, 3, 5, 5, 17], [1, 3, 3, 9, 15], [1, 3, 3, 11, 13], [3, 3, 3, 5, 17], [1, 1, 7, 9, 13], [1, 1, 7, 11, 11], [1, 3, 5, 7, 15], [1, 1, 9, 9, 11], [1, 5, 5, 5, 15], [3, 3, 3, 7, 15], [1, 3, 5, 9, 13], [1, 3, 5, 11, 11], [1, 3, 7, 7, 13], [3, 3, 5, 5, 15]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v2 : b2.all (validOddRow 31) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c2 : b2.map signature = [10000000000000011020000000399610, 10000000000000011340000000178362, 10000000000000012020000000302602, 10000000000000012140000000507706, 10000000000000012700000000566938, 10000000000000012820000000589450, 10000000000000012860000000334426, 10000000000000013140000000376650, 10000000000000013700000000417322, 10000000000000013860000000272106, 10000000000000013900000000722938, 10000000000000014260000000770698, 10000000000000014660000000457066, 10000000000000014780000000846490, 10000000000000015500000000456250, 10000000000000015660000000364986, 10000000000000015740000000544090, 10000000000000016100000000575338, 10000000000000016420000000597802, 10000000000000016500000000376650] := by cbv
theorem len2 : b2.length=20 := by rfl
def b3 : List (List ℕ) := [[3, 3, 3, 9, 13], [3, 3, 3, 11, 11], [1, 5, 5, 7, 13], [1, 3, 7, 9, 11], [1, 3, 9, 9, 9], [1, 5, 5, 9, 11], [3, 3, 5, 7, 13], [1, 5, 7, 7, 11], [3, 5, 5, 5, 13], [3, 3, 5, 9, 11], [1, 5, 7, 9, 9], [3, 3, 7, 7, 11], [1, 7, 7, 7, 9], [3, 3, 7, 9, 9], [3, 5, 5, 7, 11], [3, 5, 5, 9, 9], [5, 5, 5, 5, 11], [3, 5, 7, 7, 9], [3, 7, 7, 7, 7], [5, 5, 5, 7, 9]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v3 : b3.all (validOddRow 31) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c3 : b3.map signature = [10000000000000016740000000431082, 10000000000000017100000000454842, 10000000000000017260000000570106, 10000000000000017300000000679498, 10000000000000017820000000730458, 10000000000000018140000000636826, 10000000000000018260000000473866, 10000000000000018820000000666730, 10000000000000019100000000463450, 10000000000000019140000000530730, 10000000000000019340000000703738, 10000000000000019820000000564922, 10000000000000020020000000720202, 10000000000000020340000000599562, 10000000000000020660000000538186, 10000000000000021180000000566874, 10000000000000021500000000516250, 10000000000000021860000000586282, 10000000000000022540000000600250, 10000000000000022700000000557050] := by cbv
theorem len3 : b3.length=20 := by rfl
def b4 : List (List ℕ) := [[5, 5, 7, 7, 7], [1, 1, 1, 1, 1, 1, 25], [1, 1, 1, 1, 1, 3, 23], [1, 1, 1, 1, 1, 5, 21], [1, 1, 1, 1, 3, 3, 21], [1, 1, 1, 1, 1, 7, 19], [1, 1, 1, 1, 1, 9, 17], [1, 1, 1, 1, 1, 11, 15], [1, 1, 1, 1, 1, 13, 13], [1, 1, 1, 1, 3, 5, 19], [1, 1, 1, 3, 3, 3, 19], [1, 1, 1, 1, 3, 7, 17], [1, 1, 1, 1, 5, 5, 17], [1, 1, 1, 1, 3, 9, 15], [1, 1, 1, 1, 3, 11, 13], [1, 1, 1, 3, 3, 5, 17], [1, 1, 1, 1, 5, 7, 15], [1, 1, 3, 3, 3, 3, 17], [1, 1, 1, 3, 3, 7, 15], [1, 1, 1, 1, 5, 9, 13]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v4 : b4.all (validOddRow 31) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c4 : b4.map signature = [10000000000000023380000000569674, 35000000000000003950000000009395, 35000000000000006150000000029195, 35000000000000007950000000059795, 35000000000000008950000000070555, 35000000000000009350000000092555, 35000000000000010350000000120755, 35000000000000010950000000139595, 35000000000000011150000000146195, 35000000000000011190000000133595, 35000000000000012190000000119587, 35000000000000012870000000198347, 35000000000000013710000000242963, 35000000000000013990000000249835, 35000000000000014550000000278075, 35000000000000014710000000195355, 35000000000000015510000000348923, 35000000000000015710000000165475, 35000000000000016510000000269635, 35000000000000016590000000423635] := by cbv
theorem len4 : b4.length=20 := by rfl
def b5 : List (List ℕ) := [[1, 1, 1, 1, 5, 11, 11], [1, 1, 1, 1, 7, 7, 13], [1, 1, 1, 3, 5, 5, 15], [1, 1, 1, 3, 3, 9, 13], [1, 1, 1, 3, 3, 11, 11], [1, 1, 1, 1, 7, 9, 11], [1, 1, 3, 3, 3, 5, 15], [1, 1, 1, 1, 9, 9, 9], [1, 1, 1, 3, 5, 7, 13], [1, 3, 3, 3, 3, 3, 15], [1, 1, 1, 5, 5, 5, 13], [1, 1, 1, 3, 5, 9, 11], [1, 1, 3, 3, 3, 7, 13], [1, 1, 1, 3, 7, 7, 11], [1, 1, 3, 3, 5, 5, 13], [1, 1, 3, 3, 3, 9, 11], [1, 1, 1, 3, 7, 9, 9], [1, 1, 1, 5, 5, 7, 11], [1, 3, 3, 3, 3, 5, 13], [1, 1, 1, 5, 5, 9, 9]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v5 : b5.all (validOddRow 31) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c5 : b5.map signature = [35000000000000016950000000450395, 35000000000000017270000000483227, 35000000000000017350000000291403, 35000000000000017590000000322267, 35000000000000017950000000341155, 35000000000000018150000000560555, 35000000000000018350000000238867, 35000000000000018670000000611635, 35000000000000019110000000379115, 35000000000000019350000000200475, 35000000000000019950000000376883, 35000000000000019990000000430075, 35000000000000020110000000306355, 35000000000000020670000000468227, 35000000000000020950000000313147, 35000000000000020990000000345667, 35000000000000021190000000501835, 35000000000000021510000000448523, 35000000000000021950000000260995, 35000000000000022030000000475795] := by cbv
theorem len5 : b5.length=20 := by rfl
def b6 : List (List ℕ) := [[1, 1, 3, 3, 5, 7, 11], [1, 1, 1, 5, 7, 7, 9], [3, 3, 3, 3, 3, 3, 13], [1, 1, 3, 3, 5, 9, 9], [1, 1, 3, 5, 5, 5, 11], [1, 1, 1, 7, 7, 7, 7], [1, 3, 3, 3, 3, 7, 11], [1, 1, 3, 3, 7, 7, 9], [1, 3, 3, 3, 3, 9, 9], [1, 3, 3, 3, 5, 5, 11], [1, 1, 3, 5, 5, 7, 9], [1, 1, 3, 5, 7, 7, 7], [3, 3, 3, 3, 3, 5, 11], [1, 1, 5, 5, 5, 5, 9], [1, 3, 3, 3, 5, 7, 9], [1, 1, 5, 5, 5, 7, 7], [1, 3, 3, 3, 7, 7, 7], [1, 3, 3, 5, 5, 5, 9], [3, 3, 3, 3, 3, 7, 9], [1, 3, 3, 5, 5, 7, 7]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v6 : b6.all (validOddRow 31) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c6 : b6.map signature = [35000000000000022510000000374995, 35000000000000022710000000498011, 35000000000000022950000000219915, 35000000000000023030000000398491, 35000000000000023350000000366683, 35000000000000023390000000514403, 35000000000000023510000000311515, 35000000000000023710000000422563, 35000000000000024030000000330723, 35000000000000024350000000309667, 35000000000000024550000000405163, 35000000000000025230000000420659, 35000000000000025350000000261675, 35000000000000025390000000390131, 35000000000000025550000000344179, 35000000000000026070000000402875, 35000000000000026230000000359995, 35000000000000026390000000334075, 35000000000000026550000000291195, 35000000000000027070000000346627] := by cbv
theorem len6 : b6.length=20 := by rfl
def b7 : List (List ℕ) := [[3, 3, 3, 3, 5, 5, 9], [1, 3, 5, 5, 5, 5, 7], [3, 3, 3, 3, 5, 7, 7], [1, 5, 5, 5, 5, 5, 5], [3, 3, 3, 5, 5, 5, 7], [3, 3, 5, 5, 5, 5, 5], [1, 1, 1, 1, 1, 1, 1, 1, 23], [1, 1, 1, 1, 1, 1, 1, 3, 21], [1, 1, 1, 1, 1, 1, 1, 5, 19], [1, 1, 1, 1, 1, 1, 3, 3, 19], [1, 1, 1, 1, 1, 1, 1, 7, 17], [1, 1, 1, 1, 1, 1, 1, 9, 15], [1, 1, 1, 1, 1, 1, 1, 11, 13], [1, 1, 1, 1, 1, 1, 3, 5, 17], [1, 1, 1, 1, 1, 3, 3, 3, 17], [1, 1, 1, 1, 1, 1, 3, 7, 15], [1, 1, 1, 1, 1, 1, 5, 5, 15], [1, 1, 1, 1, 1, 1, 3, 9, 13], [1, 1, 1, 1, 1, 1, 3, 11, 11], [1, 1, 1, 1, 1, 3, 3, 5, 15]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v7 : b7.all (validOddRow 31) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c7 : b7.map signature = [35000000000000027390000000285507, 35000000000000027910000000334091, 35000000000000028070000000297355, 35000000000000028750000000321875, 35000000000000028910000000288211, 35000000000000029750000000278875, 84000000000000007000000000014868, 84000000000000009800000000037268, 84000000000000012040000000071316, 84000000000000013040000000074420, 84000000000000013720000000106260, 84000000000000014840000000134036, 84000000000000015400000000149268, 84000000000000015560000000130196, 84000000000000016560000000114356, 84000000000000017360000000184436, 84000000000000018200000000216020, 84000000000000018440000000222740, 84000000000000018800000000236468, 84000000000000019200000000175220] := by cbv
theorem len7 : b7.length=20 := by rfl
def b8 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 5, 7, 13], [1, 1, 1, 1, 3, 3, 3, 3, 15], [1, 1, 1, 1, 1, 1, 5, 9, 11], [1, 1, 1, 1, 1, 3, 3, 7, 13], [1, 1, 1, 1, 1, 1, 7, 7, 11], [1, 1, 1, 1, 1, 3, 5, 5, 13], [1, 1, 1, 1, 1, 3, 3, 9, 11], [1, 1, 1, 1, 1, 1, 7, 9, 9], [1, 1, 1, 1, 3, 3, 3, 5, 13], [1, 1, 1, 1, 1, 3, 5, 7, 11], [1, 1, 1, 3, 3, 3, 3, 3, 13], [1, 1, 1, 1, 1, 3, 5, 9, 9], [1, 1, 1, 1, 1, 5, 5, 5, 11], [1, 1, 1, 1, 3, 3, 3, 7, 11], [1, 1, 1, 1, 1, 3, 7, 7, 9], [1, 1, 1, 1, 3, 3, 3, 9, 9], [1, 1, 1, 1, 3, 3, 5, 5, 11], [1, 1, 1, 1, 1, 5, 5, 7, 9], [1, 1, 1, 1, 1, 5, 7, 7, 7], [1, 1, 1, 3, 3, 3, 3, 5, 11]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v8 : b8.all (validOddRow 31) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c8 : b8.map signature = [84000000000000019960000000293076, 84000000000000020200000000148180, 84000000000000020840000000337556, 84000000000000020960000000230516, 84000000000000021520000000379380, 84000000000000021800000000244820, 84000000000000021840000000262580, 84000000000000022040000000411668, 84000000000000022800000000202100, 84000000000000023360000000301556, 84000000000000023800000000170068, 84000000000000023880000000322964, 84000000000000024200000000299220, 84000000000000024360000000246356, 84000000000000024560000000349172, 84000000000000024880000000263092, 84000000000000025200000000250100, 84000000000000025400000000336980, 84000000000000026080000000353844, 84000000000000026200000000209620] := by cbv
theorem len8 : b8.length=20 := by rfl
def b9 : List (List ℕ) := [[1, 1, 1, 1, 3, 3, 5, 7, 9], [1, 1, 1, 1, 3, 3, 7, 7, 7], [1, 1, 3, 3, 3, 3, 3, 3, 11], [1, 1, 1, 1, 3, 5, 5, 5, 9], [1, 1, 1, 3, 3, 3, 3, 7, 9], [1, 1, 1, 1, 3, 5, 5, 7, 7], [1, 1, 1, 3, 3, 3, 5, 5, 9], [1, 1, 1, 1, 5, 5, 5, 5, 7], [1, 1, 1, 3, 3, 3, 5, 7, 7], [1, 1, 3, 3, 3, 3, 3, 5, 9], [1, 1, 1, 3, 3, 5, 5, 5, 7], [1, 1, 3, 3, 3, 3, 3, 7, 7], [1, 3, 3, 3, 3, 3, 3, 3, 9], [1, 1, 1, 3, 5, 5, 5, 5, 5], [1, 1, 3, 3, 3, 3, 5, 5, 7], [1, 1, 3, 3, 3, 5, 5, 5, 5], [1, 3, 3, 3, 3, 3, 3, 5, 7], [1, 3, 3, 3, 3, 3, 5, 5, 5], [3, 3, 3, 3, 3, 3, 3, 3, 7], [3, 3, 3, 3, 3, 3, 3, 5, 5]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v9 : b9.all (validOddRow 31) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c9 : b9.map signature = [84000000000000026400000000283124, 84000000000000027080000000299924, 84000000000000027200000000177268, 84000000000000027240000000277460, 84000000000000027400000000236884, 84000000000000027920000000290612, 84000000000000028240000000235252, 84000000000000028760000000281748, 84000000000000028920000000247316, 84000000000000029240000000199636, 84000000000000029760000000241460, 84000000000000029920000000210100, 84000000000000030240000000170100, 84000000000000030600000000235028, 84000000000000030760000000206740, 84000000000000031600000000202292, 84000000000000031760000000177076, 84000000000000032600000000174100, 84000000000000032760000000151956, 84000000000000033600000000149940] := by cbv
theorem len9 : b9.length=20 := by rfl
def b10 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 21], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 19], [1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 17], [1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 17], [1, 1, 1, 1, 1, 1, 1, 1, 1, 7, 15], [1, 1, 1, 1, 1, 1, 1, 1, 1, 9, 13], [1, 1, 1, 1, 1, 1, 1, 1, 1, 11, 11], [1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 15], [1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 15], [1, 1, 1, 1, 1, 1, 1, 1, 3, 7, 13], [1, 1, 1, 1, 1, 1, 1, 1, 5, 5, 13], [1, 1, 1, 1, 1, 1, 1, 1, 3, 9, 11], [1, 1, 1, 1, 1, 1, 1, 3, 3, 5, 13], [1, 1, 1, 1, 1, 1, 1, 1, 5, 7, 11], [1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 13], [1, 1, 1, 1, 1, 1, 1, 1, 5, 9, 9], [1, 1, 1, 1, 1, 1, 1, 3, 3, 7, 11], [1, 1, 1, 1, 1, 1, 1, 1, 7, 7, 9], [1, 1, 1, 1, 1, 1, 1, 3, 3, 9, 9], [1, 1, 1, 1, 1, 1, 1, 3, 5, 5, 11]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v10 : b10.all (validOddRow 31) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c10 : b10.map signature = [165000000000000010650000000019965, 165000000000000013890000000042645, 165000000000000016410000000076413, 165000000000000017410000000074325, 165000000000000018210000000109173, 165000000000000019290000000132285, 165000000000000019650000000140565, 165000000000000020050000000120933, 165000000000000021050000000104957, 165000000000000021810000000162885, 165000000000000022650000000184413, 165000000000000022690000000187125, 165000000000000023650000000150837, 165000000000000024210000000235173, 165000000000000024650000000127565, 165000000000000024730000000254205, 165000000000000025210000000187965, 165000000000000025410000000282261, 165000000000000025730000000201941, 165000000000000026050000000197013] := by cbv
theorem len10 : b10.length=20 := by rfl
def b11 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 3, 3, 3, 5, 11], [1, 1, 1, 1, 1, 1, 1, 3, 5, 7, 9], [1, 1, 1, 1, 1, 1, 1, 3, 7, 7, 7], [1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 11], [1, 1, 1, 1, 1, 1, 1, 5, 5, 5, 9], [1, 1, 1, 1, 1, 1, 3, 3, 3, 7, 9], [1, 1, 1, 1, 1, 1, 1, 5, 5, 7, 7], [1, 1, 1, 1, 1, 1, 3, 3, 5, 5, 9], [1, 1, 1, 1, 1, 1, 3, 3, 5, 7, 7], [1, 1, 1, 1, 1, 3, 3, 3, 3, 5, 9], [1, 1, 1, 1, 1, 1, 3, 5, 5, 5, 7], [1, 1, 1, 1, 1, 3, 3, 3, 3, 7, 7], [1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 9], [1, 1, 1, 1, 1, 1, 5, 5, 5, 5, 5], [1, 1, 1, 1, 1, 3, 3, 3, 5, 5, 7], [1, 1, 1, 1, 1, 3, 3, 5, 5, 5, 5], [1, 1, 1, 1, 3, 3, 3, 3, 3, 5, 7], [1, 1, 1, 1, 3, 3, 3, 3, 5, 5, 5], [1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 7], [1, 1, 1, 3, 3, 3, 3, 3, 3, 5, 5]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v11 : b11.all (validOddRow 31) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c11 : b11.map signature = [165000000000000027050000000163757, 165000000000000027250000000227973, 165000000000000027930000000245469, 165000000000000028050000000138245, 165000000000000028090000000226461, 165000000000000028250000000188189, 165000000000000028770000000239925, 165000000000000029090000000190325, 165000000000000029770000000202317, 165000000000000030090000000160397, 165000000000000030610000000199461, 165000000000000030770000000170405, 165000000000000031090000000136165, 165000000000000031450000000195645, 165000000000000031610000000169661, 165000000000000032450000000167445, 165000000000000032610000000144533, 165000000000000033450000000143405, 165000000000000033610000000123565, 165000000000000034450000000123013] := by cbv
theorem len11 : b11.length=20 := by rfl
def b12 : List (List ℕ) := [[1, 1, 3, 3, 3, 3, 3, 3, 3, 3, 5], [1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 19], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 17], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 15], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 15], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 7, 13], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 9, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 13], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 13], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 7, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 9, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 5, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 5, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 7, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 7, 7, 7], [1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 7, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 5, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 7, 7]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v12 : b12.all (validOddRow 31) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c12 : b12.map signature = [165000000000000035450000000105757, 165000000000000036450000000091125, 286000000000000014740000000024046, 286000000000000018260000000045166, 286000000000000020900000000075790, 286000000000000021900000000070590, 286000000000000022660000000103246, 286000000000000023540000000119086, 286000000000000024500000000106990, 286000000000000025500000000092190, 286000000000000026060000000136126, 286000000000000026580000000147054, 286000000000000026900000000150190, 286000000000000027900000000123870, 286000000000000028100000000178510, 286000000000000028780000000196414, 286000000000000028900000000104910, 286000000000000029100000000144894, 286000000000000029940000000150510, 286000000000000030620000000162142] := by cbv
theorem len12 : b12.length=20 := by rfl
def b13 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 5, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 5, 5, 7], [1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 7, 7], [1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 9], [1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 5, 5, 7], [1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 5, 5, 5], [1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 5, 7], [1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 5, 5, 5], [1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 7], [1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 5, 5], [1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 5], [1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 17], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 15], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 13], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 13], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 7, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 9, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 11]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v13 : b13.all (validOddRow 31) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c13 : b13.map signature = [286000000000000030940000000125982, 286000000000000031460000000161998, 286000000000000031620000000135246, 286000000000000031940000000106766, 286000000000000032460000000136830, 286000000000000033300000000136558, 286000000000000033460000000115950, 286000000000000034300000000116382, 286000000000000034460000000098846, 286000000000000035300000000099470, 286000000000000036300000000085310, 286000000000000037300000000073390, 455000000000000019110000000026663, 455000000000000022750000000044863, 455000000000000025350000000070343, 455000000000000026350000000063727, 455000000000000026910000000090623, 455000000000000027430000000098215, 455000000000000028750000000089743, 455000000000000029750000000077047] := by cbv
theorem len13 : b13.length=20 := by rfl
def b14 : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 7, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 5, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 7, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 5, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 7, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 9], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 5, 5, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 5, 5, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 5, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 5, 5, 5], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 5, 5], [1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 5], [1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 15], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 13], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 11]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem v14 : b14.all (validOddRow 31) = true := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem c14 : b14.map signature = [455000000000000029950000000106783, 455000000000000030790000000115591, 455000000000000031470000000126575, 455000000000000031790000000096175, 455000000000000032470000000104407, 455000000000000032790000000081687, 455000000000000033310000000108031, 455000000000000034150000000109415, 455000000000000034310000000091111, 455000000000000035150000000092815, 455000000000000035310000000077583, 455000000000000036150000000079095, 455000000000000037150000000067743, 455000000000000038150000000058247, 680000000000000023600000000027560, 680000000000000027200000000041960, 680000000000000029600000000061160] := by cbv
theorem len14 : b14.length=17 := by rfl
def rows : List (List ℕ) := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem cert : lowerCheck 31 rows=true := by
  simp only [lowerCheck,Bool.and_eq_true,rows,List.all_append,List.map_append,v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,Bool.true_and]
  cbv
theorem rlen : rows.length=297 := by simp only [rows,List.length_append,len0,len1,len2,len3,len4,len5,len6,len7,len8,len9,len10,len11,len12,len13,len14] <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s0 : (longSegment 31 0).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s1 : (longSegment 31 1).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s2 : (longSegment 31 2).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s3 : (longSegment 31 3).length=0 := by rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s4 : (longSegment 31 4).length=120 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s5 : (longSegment 31 5).length=85 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s6 : (longSegment 31 6).length=15 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s7 : (longSegment 31 7).length=1 := by cbv
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s8 : (longSegment 31 8).length=0 := by rw [longSegment_empty 31 8 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s9 : (longSegment 31 9).length=0 := by rw [longSegment_empty 31 9 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s10 : (longSegment 31 10).length=0 := by rw [longSegment_empty 31 10 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s11 : (longSegment 31 11).length=0 := by rw [longSegment_empty 31 11 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s12 : (longSegment 31 12).length=0 := by rw [longSegment_empty 31 12 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s13 : (longSegment 31 13).length=0 := by rw [longSegment_empty 31 13 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s14 : (longSegment 31 14).length=0 := by rw [longSegment_empty 31 14 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s15 : (longSegment 31 15).length=0 := by rw [longSegment_empty 31 15 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s16 : (longSegment 31 16).length=0 := by rw [longSegment_empty 31 16 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s17 : (longSegment 31 17).length=0 := by rw [longSegment_empty 31 17 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s18 : (longSegment 31 18).length=0 := by rw [longSegment_empty 31 18 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s19 : (longSegment 31 19).length=0 := by rw [longSegment_empty 31 19 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s20 : (longSegment 31 20).length=0 := by rw [longSegment_empty 31 20 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s21 : (longSegment 31 21).length=0 := by rw [longSegment_empty 31 21 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s22 : (longSegment 31 22).length=0 := by rw [longSegment_empty 31 22 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s23 : (longSegment 31 23).length=0 := by rw [longSegment_empty 31 23 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s24 : (longSegment 31 24).length=0 := by rw [longSegment_empty 31 24 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s25 : (longSegment 31 25).length=0 := by rw [longSegment_empty 31 25 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s26 : (longSegment 31 26).length=0 := by rw [longSegment_empty 31 26 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s27 : (longSegment 31 27).length=0 := by rw [longSegment_empty 31 27 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s28 : (longSegment 31 28).length=0 := by rw [longSegment_empty 31 28 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s29 : (longSegment 31 29).length=0 := by rw [longSegment_empty 31 29 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s30 : (longSegment 31 30).length=0 := by rw [longSegment_empty 31 30 (by decide)]; rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem s31 : (longSegment 31 31).length=0 := by rw [longSegment_empty 31 31 (by decide)]; rfl
theorem q0 : ((List.range 0).flatMap (longSegment 31)).length=0 := rfl
theorem q1 : ((List.range 1).flatMap (longSegment 31)).length=0 := by
  change ((List.range (0+1)).flatMap (longSegment 31)).length=_
  rw [range_count_succ,q0,s0]
theorem q2 : ((List.range 2).flatMap (longSegment 31)).length=0 := by
  change ((List.range (1+1)).flatMap (longSegment 31)).length=_
  rw [range_count_succ,q1,s1]
theorem q3 : ((List.range 3).flatMap (longSegment 31)).length=0 := by
  change ((List.range (2+1)).flatMap (longSegment 31)).length=_
  rw [range_count_succ,q2,s2]
theorem q4 : ((List.range 4).flatMap (longSegment 31)).length=0 := by
  change ((List.range (3+1)).flatMap (longSegment 31)).length=_
  rw [range_count_succ,q3,s3]
theorem q5 : ((List.range 5).flatMap (longSegment 31)).length=120 := by
  change ((List.range (4+1)).flatMap (longSegment 31)).length=_
  rw [range_count_succ,q4,s4]
theorem q6 : ((List.range 6).flatMap (longSegment 31)).length=205 := by
  change ((List.range (5+1)).flatMap (longSegment 31)).length=_
  rw [range_count_succ,q5,s5]
theorem q7 : ((List.range 7).flatMap (longSegment 31)).length=220 := by
  change ((List.range (6+1)).flatMap (longSegment 31)).length=_
  rw [range_count_succ,q6,s6]
theorem q8 : ((List.range 8).flatMap (longSegment 31)).length=221 := by
  change ((List.range (7+1)).flatMap (longSegment 31)).length=_
  rw [range_count_succ,q7,s7]
theorem q9 : ((List.range 9).flatMap (longSegment 31)).length=221 := by
  change ((List.range (8+1)).flatMap (longSegment 31)).length=_
  rw [range_count_succ,q8,s8]
theorem q10 : ((List.range 10).flatMap (longSegment 31)).length=221 := by
  change ((List.range (9+1)).flatMap (longSegment 31)).length=_
  rw [range_count_succ,q9,s9]
theorem q11 : ((List.range 11).flatMap (longSegment 31)).length=221 := by
  change ((List.range (10+1)).flatMap (longSegment 31)).length=_
  rw [range_count_succ,q10,s10]
theorem q12 : ((List.range 12).flatMap (longSegment 31)).length=221 := by
  change ((List.range (11+1)).flatMap (longSegment 31)).length=_
  rw [range_count_succ,q11,s11]
theorem q13 : ((List.range 13).flatMap (longSegment 31)).length=221 := by
  change ((List.range (12+1)).flatMap (longSegment 31)).length=_
  rw [range_count_succ,q12,s12]
theorem q14 : ((List.range 14).flatMap (longSegment 31)).length=221 := by
  change ((List.range (13+1)).flatMap (longSegment 31)).length=_
  rw [range_count_succ,q13,s13]
theorem q15 : ((List.range 15).flatMap (longSegment 31)).length=221 := by
  change ((List.range (14+1)).flatMap (longSegment 31)).length=_
  rw [range_count_succ,q14,s14]
theorem q16 : ((List.range 16).flatMap (longSegment 31)).length=221 := by
  change ((List.range (15+1)).flatMap (longSegment 31)).length=_
  rw [range_count_succ,q15,s15]
theorem q17 : ((List.range 17).flatMap (longSegment 31)).length=221 := by
  change ((List.range (16+1)).flatMap (longSegment 31)).length=_
  rw [range_count_succ,q16,s16]
theorem q18 : ((List.range 18).flatMap (longSegment 31)).length=221 := by
  change ((List.range (17+1)).flatMap (longSegment 31)).length=_
  rw [range_count_succ,q17,s17]
theorem q19 : ((List.range 19).flatMap (longSegment 31)).length=221 := by
  change ((List.range (18+1)).flatMap (longSegment 31)).length=_
  rw [range_count_succ,q18,s18]
theorem q20 : ((List.range 20).flatMap (longSegment 31)).length=221 := by
  change ((List.range (19+1)).flatMap (longSegment 31)).length=_
  rw [range_count_succ,q19,s19]
theorem q21 : ((List.range 21).flatMap (longSegment 31)).length=221 := by
  change ((List.range (20+1)).flatMap (longSegment 31)).length=_
  rw [range_count_succ,q20,s20]
theorem q22 : ((List.range 22).flatMap (longSegment 31)).length=221 := by
  change ((List.range (21+1)).flatMap (longSegment 31)).length=_
  rw [range_count_succ,q21,s21]
theorem q23 : ((List.range 23).flatMap (longSegment 31)).length=221 := by
  change ((List.range (22+1)).flatMap (longSegment 31)).length=_
  rw [range_count_succ,q22,s22]
theorem q24 : ((List.range 24).flatMap (longSegment 31)).length=221 := by
  change ((List.range (23+1)).flatMap (longSegment 31)).length=_
  rw [range_count_succ,q23,s23]
theorem q25 : ((List.range 25).flatMap (longSegment 31)).length=221 := by
  change ((List.range (24+1)).flatMap (longSegment 31)).length=_
  rw [range_count_succ,q24,s24]
theorem q26 : ((List.range 26).flatMap (longSegment 31)).length=221 := by
  change ((List.range (25+1)).flatMap (longSegment 31)).length=_
  rw [range_count_succ,q25,s25]
theorem q27 : ((List.range 27).flatMap (longSegment 31)).length=221 := by
  change ((List.range (26+1)).flatMap (longSegment 31)).length=_
  rw [range_count_succ,q26,s26]
theorem q28 : ((List.range 28).flatMap (longSegment 31)).length=221 := by
  change ((List.range (27+1)).flatMap (longSegment 31)).length=_
  rw [range_count_succ,q27,s27]
theorem q29 : ((List.range 29).flatMap (longSegment 31)).length=221 := by
  change ((List.range (28+1)).flatMap (longSegment 31)).length=_
  rw [range_count_succ,q28,s28]
theorem q30 : ((List.range 30).flatMap (longSegment 31)).length=221 := by
  change ((List.range (29+1)).flatMap (longSegment 31)).length=_
  rw [range_count_succ,q29,s29]
theorem q31 : ((List.range 31).flatMap (longSegment 31)).length=221 := by
  change ((List.range (30+1)).flatMap (longSegment 31)).length=_
  rw [range_count_succ,q30,s30]
theorem q32 : ((List.range 32).flatMap (longSegment 31)).length=221 := by
  change ((List.range (31+1)).flatMap (longSegment 31)).length=_
  rw [range_count_succ,q31,s31]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option cbv.maxSteps 30000000 in
theorem single : (singletonProducts 31).length=75 := by
  unfold singletonProducts codes
  rw [show (tuples (fun _ => True) 0 3 31 1).map List.prod = [29, 56, 81, 104, 125, 144, 161, 176, 189, 200, 209, 216, 221, 224, 225, 108, 156, 200, 240, 276, 308, 336, 360, 380, 396, 408, 416, 420, 225, 288, 345, 396, 441, 480, 513, 540, 561, 576, 585, 588, 368, 440, 504, 560, 608, 648, 680, 704, 720, 728, 525, 600, 665, 720, 765, 800, 825, 840, 845, 684, 756, 816, 864, 900, 924, 936, 833, 896, 945, 980, 1001, 1008, 960, 1008, 1040, 1056, 1053, 1080, 1089, 1100] from by cbv]
  have hsort : ([29, 56, 81, 104, 125, 144, 161, 176, 189, 200, 209, 216, 221, 224, 225, 108, 156, 200, 240, 276, 308, 336, 360, 380, 396, 408, 416, 420, 225, 288, 345, 396, 441, 480, 513, 540, 561, 576, 585, 588, 368, 440, 504, 560, 608, 648, 680, 704, 720, 728, 525, 600, 665, 720, 765, 800, 825, 840, 845, 684, 756, 816, 864, 900, 924, 936, 833, 896, 945, 980, 1001, 1008, 960, 1008, 1040, 1056, 1053, 1080, 1089, 1100] : List ℕ).mergeSort (·≤·) = [29, 56, 81, 104, 108, 125, 144, 156, 161, 176, 189, 200, 200, 209, 216, 221, 224, 225, 225, 240, 276, 288, 308, 336, 345, 360, 368, 380, 396, 396, 408, 416, 420, 440, 441, 480, 504, 513, 525, 540, 560, 561, 576, 585, 588, 600, 608, 648, 665, 680, 684, 704, 720, 720, 728, 756, 765, 800, 816, 825, 833, 840, 845, 864, 896, 900, 924, 936, 945, 960, 980, 1001, 1008, 1008, 1040, 1053, 1056, 1080, 1089, 1100] := by
    apply List.Perm.eq_of_pairwise (fun a b _ _ h1 h2=>Nat.le_antisymm h1 h2)
    · exact List.sortedLE_mergeSort.pairwise
    · decide
    · exact (List.mergeSort_perm _ _).trans (by decide)
  rw [hsort]
  cbv
theorem up : 1+(longStrict 31).length+(singletonProducts 31).length≤rows.length := by rw [longStrict_length,q32,single,rlen]
theorem result : Arxiv.«2408.13346».distinctCount 3 31 ≤ Arxiv.«2408.13346».oddCount 3 31 := fastSmall_sound 31 rows cert up
#print axioms result
end Block31
