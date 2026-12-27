module

public import UpperCount1_0
public import UpperCount2_0
public import UpperCount2_1
public import UpperCount2_2
public import UpperCount2_3
public import UpperCount2_4
public import UpperCount2_5
public import UpperCount2_6

/-! # UpperCount3_4: proof of Ballantine–Beck–Merca Conjecture 1(ii). -/

@[expose] public section
namespace UpperCert
open TripleFinite
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_125_11 : countSmart 3 125 11=200 := by
  rw [countSmart]
  have hf : (List.range (125/3+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_114_11,c_2_112_13,c_2_110_15,c_2_108_17,c_2_106_19,c_2_104_21,c_2_102_23,c_2_100_25,c_2_98_27,c_2_96_29,c_2_94_31,c_2_92_33,c_2_90_35,c_2_88_37,c_2_86_39,c_2_84_41]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_127_5 : countSmart 3 127 5=290 := by
  rw [countSmart]
  have hf : (List.range (127/3+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_122_5,c_2_120_7,c_2_118_9,c_2_116_11,c_2_114_13,c_2_112_15,c_2_110_17,c_2_108_19,c_2_106_21,c_2_104_23,c_2_102_25,c_2_100_27,c_2_98_29,c_2_96_31,c_2_94_33,c_2_92_35,c_2_90_37,c_2_88_39,c_2_86_41]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_127_7 : countSmart 3 127 7=261 := by
  rw [countSmart]
  have hf : (List.range (127/3+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_120_7,c_2_118_9,c_2_116_11,c_2_114_13,c_2_112_15,c_2_110_17,c_2_108_19,c_2_106_21,c_2_104_23,c_2_102_25,c_2_100_27,c_2_98_29,c_2_96_31,c_2_94_33,c_2_92_35,c_2_90_37,c_2_88_39,c_2_86_41]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_127_9 : countSmart 3 127 9=234 := by
  rw [countSmart]
  have hf : (List.range (127/3+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_118_9,c_2_116_11,c_2_114_13,c_2_112_15,c_2_110_17,c_2_108_19,c_2_106_21,c_2_104_23,c_2_102_25,c_2_100_27,c_2_98_29,c_2_96_31,c_2_94_33,c_2_92_35,c_2_90_37,c_2_88_39,c_2_86_41]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_129_3 : countSmart 3 129 3=331 := by
  rw [countSmart]
  have hf : (List.range (129/3+1)).filter (fun a => decide (3≤a ∧ Odd a)) = [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_126_3,c_2_124_5,c_2_122_7,c_2_120_9,c_2_118_11,c_2_116_13,c_2_114_15,c_2_112_17,c_2_110_19,c_2_108_21,c_2_106_23,c_2_104_25,c_2_102_27,c_2_100_29,c_2_98_31,c_2_96_33,c_2_94_35,c_2_92_37,c_2_90_39,c_2_88_41,c_2_86_43]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_129_5 : countSmart 3 129 5=300 := by
  rw [countSmart]
  have hf : (List.range (129/3+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_124_5,c_2_122_7,c_2_120_9,c_2_118_11,c_2_116_13,c_2_114_15,c_2_112_17,c_2_110_19,c_2_108_21,c_2_106_23,c_2_104_25,c_2_102_27,c_2_100_29,c_2_98_31,c_2_96_33,c_2_94_35,c_2_92_37,c_2_90_39,c_2_88_41,c_2_86_43]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_129_7 : countSmart 3 129 7=271 := by
  rw [countSmart]
  have hf : (List.range (129/3+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_122_7,c_2_120_9,c_2_118_11,c_2_116_13,c_2_114_15,c_2_112_17,c_2_110_19,c_2_108_21,c_2_106_23,c_2_104_25,c_2_102_27,c_2_100_29,c_2_98_31,c_2_96_33,c_2_94_35,c_2_92_37,c_2_90_39,c_2_88_41,c_2_86_43]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_131_3 : countSmart 3 131 3=341 := by
  rw [countSmart]
  have hf : (List.range (131/3+1)).filter (fun a => decide (3≤a ∧ Odd a)) = [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_128_3,c_2_126_5,c_2_124_7,c_2_122_9,c_2_120_11,c_2_118_13,c_2_116_15,c_2_114_17,c_2_112_19,c_2_110_21,c_2_108_23,c_2_106_25,c_2_104_27,c_2_102_29,c_2_100_31,c_2_98_33,c_2_96_35,c_2_94_37,c_2_92_39,c_2_90_41,c_2_88_43]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_131_5 : countSmart 3 131 5=310 := by
  rw [countSmart]
  have hf : (List.range (131/3+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_126_5,c_2_124_7,c_2_122_9,c_2_120_11,c_2_118_13,c_2_116_15,c_2_114_17,c_2_112_19,c_2_110_21,c_2_108_23,c_2_106_25,c_2_104_27,c_2_102_29,c_2_100_31,c_2_98_33,c_2_96_35,c_2_94_37,c_2_92_39,c_2_90_41,c_2_88_43]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_133_3 : countSmart 3 133 3=352 := by
  rw [countSmart]
  have hf : (List.range (133/3+1)).filter (fun a => decide (3≤a ∧ Odd a)) = [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_130_3,c_2_128_5,c_2_126_7,c_2_124_9,c_2_122_11,c_2_120_13,c_2_118_15,c_2_116_17,c_2_114_19,c_2_112_21,c_2_110_23,c_2_108_25,c_2_106_27,c_2_104_29,c_2_102_31,c_2_100_33,c_2_98_35,c_2_96_37,c_2_94_39,c_2_92_41,c_2_90_43]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_3_135_1 : countSmart 3 135 1=397 := by
  rw [countSmart]
  have hf : (List.range (135/3+1)).filter (fun a => decide (1≤a ∧ Odd a)) = [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_2_134_1,c_2_132_3,c_2_130_5,c_2_128_7,c_2_126_9,c_2_124_11,c_2_122_13,c_2_120_15,c_2_118_17,c_2_116_19,c_2_114_21,c_2_112_23,c_2_110_25,c_2_108_27,c_2_106_29,c_2_104_31,c_2_102_33,c_2_100_35,c_2_98_37,c_2_96_39,c_2_94_41,c_2_92_43,c_2_90_45]
  <;> decide
end UpperCert
