module

public import UpperCount1_0
public import UpperCount2_0
public import UpperCount2_1
public import UpperCount2_2
public import UpperCount2_3
public import UpperCount2_4
public import UpperCount2_5
public import UpperCount2_6
public import UpperCount3_0
public import UpperCount3_1
public import UpperCount3_2
public import UpperCount3_3
public import UpperCount3_4
public import UpperCount4_0
public import UpperCount4_1
public import UpperCount4_2

/-! # UpperCount5_0: proof of Ballantine–Beck–Merca Conjecture 1(ii). -/

@[expose] public section
namespace UpperCert
open TripleFinite
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_43_7 : countSmart 5 43 7=5 := by
  rw [countSmart]
  have hf : (List.range (43/5+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_36_7]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_45_5 : countSmart 5 45 5=30 := by
  rw [countSmart]
  have hf : (List.range (45/5+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_40_5,c_4_38_7,c_4_36_9]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_45_9 : countSmart 5 45 9=1 := by
  rw [countSmart]
  have hf : (List.range (45/5+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_36_9]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_47_3 : countSmart 5 47 3=101 := by
  rw [countSmart]
  have hf : (List.range (47/5+1)).filter (fun a => decide (3≤a ∧ Odd a)) = [3, 5, 7, 9] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_44_3,c_4_42_5,c_4_40_7,c_4_38_9]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_47_7 : countSmart 5 47 7=10 := by
  rw [countSmart]
  have hf : (List.range (47/5+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_40_7,c_4_38_9]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_49_1 : countSmart 5 49 1=255 := by
  rw [countSmart]
  have hf : (List.range (49/5+1)).filter (fun a => decide (1≤a ∧ Odd a)) = [1, 3, 5, 7, 9] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_48_1,c_4_46_3,c_4_44_5,c_4_42_7,c_4_40_9]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_49_5 : countSmart 5 49 5=47 := by
  rw [countSmart]
  have hf : (List.range (49/5+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_44_5,c_4_42_7,c_4_40_9]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_51_3 : countSmart 5 51 3=141 := by
  rw [countSmart]
  have hf : (List.range (51/5+1)).filter (fun a => decide (3≤a ∧ Odd a)) = [3, 5, 7, 9] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_48_3,c_4_46_5,c_4_44_7,c_4_42_9]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_53_1 : countSmart 5 53 1=333 := by
  rw [countSmart]
  have hf : (List.range (53/5+1)).filter (fun a => decide (1≤a ∧ Odd a)) = [1, 3, 5, 7, 9] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_52_1,c_4_50_3,c_4_48_5,c_4_46_7,c_4_44_9]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_53_9 : countSmart 5 53 9=5 := by
  rw [countSmart]
  have hf : (List.range (53/5+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_44_9]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_55_7 : countSmart 5 55 7=30 := by
  rw [countSmart]
  have hf : (List.range (55/5+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_48_7,c_4_46_9,c_4_44_11]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_57_5 : countSmart 5 57 5=101 := by
  rw [countSmart]
  have hf : (List.range (57/5+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_52_5,c_4_50_7,c_4_48_9,c_4_46_11]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_59_3 : countSmart 5 59 3=255 := by
  rw [countSmart]
  have hf : (List.range (59/5+1)).filter (fun a => decide (3≤a ∧ Odd a)) = [3, 5, 7, 9, 11] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_56_3,c_4_54_5,c_4_52_7,c_4_50_9,c_4_48_11]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_61_1 : countSmart 5 61 1=540 := by
  rw [countSmart]
  have hf : (List.range (61/5+1)).filter (fun a => decide (1≤a ∧ Odd a)) = [1, 3, 5, 7, 9, 11] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_60_1,c_4_58_3,c_4_56_5,c_4_54_7,c_4_52_9,c_4_50_11]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_65_13 : countSmart 5 65 13=1 := by
  rw [countSmart]
  have hf : (List.range (65/5+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_52_13]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_67_11 : countSmart 5 67 11=10 := by
  rw [countSmart]
  have hf : (List.range (67/5+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_56_11,c_4_54_13]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_69_9 : countSmart 5 69 9=47 := by
  rw [countSmart]
  have hf : (List.range (69/5+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_60_9,c_4_58_11,c_4_56_13]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_71_7 : countSmart 5 71 7=141 := by
  rw [countSmart]
  have hf : (List.range (71/5+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_64_7,c_4_62_9,c_4_60_11,c_4_58_13]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_73_5 : countSmart 5 73 5=333 := by
  rw [countSmart]
  have hf : (List.range (73/5+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11, 13] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_68_5,c_4_66_7,c_4_64_9,c_4_62_11,c_4_60_13]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_75_3 : countSmart 5 75 3=674 := by
  rw [countSmart]
  have hf : (List.range (75/5+1)).filter (fun a => decide (3≤a ∧ Odd a)) = [3, 5, 7, 9, 11, 13, 15] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_72_3,c_4_70_5,c_4_68_7,c_4_66_9,c_4_64_11,c_4_62_13,c_4_60_15]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_77_1 : countSmart 5 77 1=1226 := by
  rw [countSmart]
  have hf : (List.range (77/5+1)).filter (fun a => decide (1≤a ∧ Odd a)) = [1, 3, 5, 7, 9, 11, 13, 15] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_76_1,c_4_74_3,c_4_72_5,c_4_70_7,c_4_68_9,c_4_66_11,c_4_64_13,c_4_62_15]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_91_17 : countSmart 5 91 17=3 := by
  rw [countSmart]
  have hf : (List.range (91/5+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_74_17]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_93_15 : countSmart 5 93 15=23 := by
  rw [countSmart]
  have hf : (List.range (93/5+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_78_15,c_4_76_17]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_95_13 : countSmart 5 95 13=84 := by
  rw [countSmart]
  have hf : (List.range (95/5+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_82_13,c_4_80_15,c_4_78_17,c_4_76_19]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_97_11 : countSmart 5 97 11=221 := by
  rw [countSmart]
  have hf : (List.range (97/5+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17, 19] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_86_11,c_4_84_13,c_4_82_15,c_4_80_17,c_4_78_19]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_99_9 : countSmart 5 99 9=480 := by
  rw [countSmart]
  have hf : (List.range (99/5+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15, 17, 19] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_90_9,c_4_88_11,c_4_86_13,c_4_84_15,c_4_82_17,c_4_80_19]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_101_7 : countSmart 5 101 7=918 := by
  rw [countSmart]
  have hf : (List.range (101/5+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13, 15, 17, 19] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_94_7,c_4_92_9,c_4_90_11,c_4_88_13,c_4_86_15,c_4_84_17,c_4_82_19]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_103_5 : countSmart 5 103 5=1602 := by
  rw [countSmart]
  have hf : (List.range (103/5+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11, 13, 15, 17, 19] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_98_5,c_4_96_7,c_4_94_9,c_4_92_11,c_4_90_13,c_4_88_15,c_4_86_17,c_4_84_19]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_105_3 : countSmart 5 105 3=2611 := by
  rw [countSmart]
  have hf : (List.range (105/5+1)).filter (fun a => decide (3≤a ∧ Odd a)) = [3, 5, 7, 9, 11, 13, 15, 17, 19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_102_3,c_4_100_5,c_4_98_7,c_4_96_9,c_4_94_11,c_4_92_13,c_4_90_15,c_4_88_17,c_4_86_19,c_4_84_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_107_1 : countSmart 5 107 1=4033 := by
  rw [countSmart]
  have hf : (List.range (107/5+1)).filter (fun a => decide (1≤a ∧ Odd a)) = [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_106_1,c_4_104_3,c_4_102_5,c_4_100_7,c_4_98_9,c_4_96_11,c_4_94_13,c_4_92_15,c_4_90_17,c_4_88_19,c_4_86_21]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_115_23 : countSmart 5 115 23=1 := by
  rw [countSmart]
  have hf : (List.range (115/5+1)).filter (fun a => decide (23≤a ∧ Odd a)) = [23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_92_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_117_21 : countSmart 5 117 21=10 := by
  rw [countSmart]
  have hf : (List.range (117/5+1)).filter (fun a => decide (21≤a ∧ Odd a)) = [21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_96_21,c_4_94_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_119_19 : countSmart 5 119 19=47 := by
  rw [countSmart]
  have hf : (List.range (119/5+1)).filter (fun a => decide (19≤a ∧ Odd a)) = [19, 21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_100_19,c_4_98_21,c_4_96_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_121_17 : countSmart 5 121 17=141 := by
  rw [countSmart]
  have hf : (List.range (121/5+1)).filter (fun a => decide (17≤a ∧ Odd a)) = [17, 19, 21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_104_17,c_4_102_19,c_4_100_21,c_4_98_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_123_15 : countSmart 5 123 15=333 := by
  rw [countSmart]
  have hf : (List.range (123/5+1)).filter (fun a => decide (15≤a ∧ Odd a)) = [15, 17, 19, 21, 23] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_108_15,c_4_106_17,c_4_104_19,c_4_102_21,c_4_100_23]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_125_13 : countSmart 5 125 13=674 := by
  rw [countSmart]
  have hf : (List.range (125/5+1)).filter (fun a => decide (13≤a ∧ Odd a)) = [13, 15, 17, 19, 21, 23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_112_13,c_4_110_15,c_4_108_17,c_4_106_19,c_4_104_21,c_4_102_23,c_4_100_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_127_11 : countSmart 5 127 11=1226 := by
  rw [countSmart]
  have hf : (List.range (127/5+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17, 19, 21, 23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_116_11,c_4_114_13,c_4_112_15,c_4_110_17,c_4_108_19,c_4_106_21,c_4_104_23,c_4_102_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_129_9 : countSmart 5 129 9=2062 := by
  rw [countSmart]
  have hf : (List.range (129/5+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15, 17, 19, 21, 23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_120_9,c_4_118_11,c_4_116_13,c_4_114_15,c_4_112_17,c_4_110_19,c_4_108_21,c_4_106_23,c_4_104_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_131_7 : countSmart 5 131 7=3266 := by
  rw [countSmart]
  have hf : (List.range (131/5+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13, 15, 17, 19, 21, 23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_124_7,c_4_122_9,c_4_120_11,c_4_118_13,c_4_116_15,c_4_114_17,c_4_112_19,c_4_110_21,c_4_108_23,c_4_106_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_133_5 : countSmart 5 133 5=4932 := by
  rw [countSmart]
  have hf : (List.range (133/5+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_128_5,c_4_126_7,c_4_124_9,c_4_122_11,c_4_120_13,c_4_118_15,c_4_116_17,c_4_114_19,c_4_112_21,c_4_110_23,c_4_108_25]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_135_3 : countSmart 5 135 3=7166 := by
  rw [countSmart]
  have hf : (List.range (135/5+1)).filter (fun a => decide (3≤a ∧ Odd a)) = [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_132_3,c_4_130_5,c_4_128_7,c_4_126_9,c_4_124_11,c_4_122_13,c_4_120_15,c_4_118_17,c_4_116_19,c_4_114_21,c_4_112_23,c_4_110_25,c_4_108_27]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_5_137_1 : countSmart 5 137 1=10083 := by
  rw [countSmart]
  have hf : (List.range (137/5+1)).filter (fun a => decide (1≤a ∧ Odd a)) = [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_4_136_1,c_4_134_3,c_4_132_5,c_4_130_7,c_4_128_9,c_4_126_11,c_4_124_13,c_4_122_15,c_4_120_17,c_4_118_19,c_4_116_21,c_4_114_23,c_4_112_25,c_4_110_27]
  <;> decide
end UpperCert
