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

/-! # UpperCount4_2: proof of Ballantine–Beck–Merca Conjecture 1(ii). -/

@[expose] public section
namespace UpperCert
open TripleFinite
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_126_9 : countSmart 4 126 9=864 := by
  rw [countSmart]
  have hf : (List.range (126/4+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_117_9,c_3_115_11,c_3_113_13,c_3_111_15,c_3_109_17,c_3_107_19,c_3_105_21,c_3_103_23,c_3_101_25,c_3_99_27,c_3_97_29,c_3_95_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_126_11 : countSmart 4 126 11=672 := by
  rw [countSmart]
  have hf : (List.range (126/4+1)).filter (fun a => decide (11≤a ∧ Odd a)) = [11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_115_11,c_3_113_13,c_3_111_15,c_3_109_17,c_3_107_19,c_3_105_21,c_3_103_23,c_3_101_25,c_3_99_27,c_3_97_29,c_3_95_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_128_5 : countSmart 4 128 5=1425 := by
  rw [countSmart]
  have hf : (List.range (128/4+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_123_5,c_3_121_7,c_3_119_9,c_3_117_11,c_3_115_13,c_3_113_15,c_3_111_17,c_3_109_19,c_3_107_21,c_3_105_23,c_3_103_25,c_3_101_27,c_3_99_29,c_3_97_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_128_7 : countSmart 4 128 7=1154 := by
  rw [countSmart]
  have hf : (List.range (128/4+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_121_7,c_3_119_9,c_3_117_11,c_3_115_13,c_3_113_15,c_3_111_17,c_3_109_19,c_3_107_21,c_3_105_23,c_3_103_25,c_3_101_27,c_3_99_29,c_3_97_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_128_9 : countSmart 4 128 9=920 := by
  rw [countSmart]
  have hf : (List.range (128/4+1)).filter (fun a => decide (9≤a ∧ Odd a)) = [9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_119_9,c_3_117_11,c_3_115_13,c_3_113_15,c_3_111_17,c_3_109_19,c_3_107_21,c_3_105_23,c_3_103_25,c_3_101_27,c_3_99_29,c_3_97_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_130_5 : countSmart 4 130 5=1495 := by
  rw [countSmart]
  have hf : (List.range (130/4+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_125_5,c_3_123_7,c_3_121_9,c_3_119_11,c_3_117_13,c_3_115_15,c_3_113_17,c_3_111_19,c_3_109_21,c_3_107_23,c_3_105_25,c_3_103_27,c_3_101_29,c_3_99_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_130_7 : countSmart 4 130 7=1215 := by
  rw [countSmart]
  have hf : (List.range (130/4+1)).filter (fun a => decide (7≤a ∧ Odd a)) = [7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_123_7,c_3_121_9,c_3_119_11,c_3_117_13,c_3_115_15,c_3_113_17,c_3_111_19,c_3_109_21,c_3_107_23,c_3_105_25,c_3_103_27,c_3_101_29,c_3_99_31]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_132_3 : countSmart 4 132 3=1906 := by
  rw [countSmart]
  have hf : (List.range (132/4+1)).filter (fun a => decide (3≤a ∧ Odd a)) = [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_129_3,c_3_127_5,c_3_125_7,c_3_123_9,c_3_121_11,c_3_119_13,c_3_117_15,c_3_115_17,c_3_113_19,c_3_111_21,c_3_109_23,c_3_107_25,c_3_105_27,c_3_103_29,c_3_101_31,c_3_99_33]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_132_5 : countSmart 4 132 5=1575 := by
  rw [countSmart]
  have hf : (List.range (132/4+1)).filter (fun a => decide (5≤a ∧ Odd a)) = [5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_127_5,c_3_125_7,c_3_123_9,c_3_121_11,c_3_119_13,c_3_117_15,c_3_115_17,c_3_113_19,c_3_111_21,c_3_109_23,c_3_107_25,c_3_105_27,c_3_103_29,c_3_101_31,c_3_99_33]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_134_3 : countSmart 4 134 3=1991 := by
  rw [countSmart]
  have hf : (List.range (134/4+1)).filter (fun a => decide (3≤a ∧ Odd a)) = [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_131_3,c_3_129_5,c_3_127_7,c_3_125_9,c_3_123_11,c_3_121_13,c_3_119_15,c_3_117_17,c_3_115_19,c_3_113_21,c_3_111_23,c_3_109_25,c_3_107_27,c_3_105_29,c_3_103_31,c_3_101_33]
  <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_4_136_1 : countSmart 4 136 1=2484 := by
  rw [countSmart]
  have hf : (List.range (136/4+1)).filter (fun a => decide (1≤a ∧ Odd a)) = [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
  rw [hf]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil ,c_3_135_1,c_3_133_3,c_3_131_5,c_3_129_7,c_3_127_9,c_3_125_11,c_3_123_13,c_3_121_15,c_3_119_17,c_3_117_19,c_3_115_21,c_3_113_23,c_3_111_25,c_3_109_27,c_3_107_29,c_3_105_31,c_3_103_33]
  <;> decide
end UpperCert
